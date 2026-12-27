import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/- The online quantifiers, including a single rule for all stream lengths.
   Causality is pointwise on the whole revealed prefix. -/
namespace Forecast
open Finset
noncomputable section
abbrev Row (m : ℕ) := Fin m → ℝ
abbrev Table (n m : ℕ) := Fin n → Row m
abbrev Allocation (n m : ℕ) := Fin m → Fin n

def Predictions (p : Table n m) : Prop :=
  ∀ i, (∀ r, 0 ≤ p i r) ∧ (∀ r s, r ≤ s → p i s ≤ p i r)

def Valid (t : Table n m) : Prop := ∀ i g, 0 ≤ t i g

-- The bijection is existential. It need not be the online matching.
def Promise (p t : Row m) (q : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ r, t (σ r) ≤ p r ∧ p r ≤ q * t (σ r)

def Own (a : Allocation n m) (i : Fin n) : Finset (Fin m) :=
  univ.filter fun g => a g = i

-- A partition of the complement is encoded by a label on every item.
-- Labels on the own bundle have no effect. The deleted item may be a zero.
def EEFX (a : Allocation n m) (i : Fin n) (t : Row m) (α : ℝ) : Prop :=
  ∃ b : Fin m → Fin (n-1), ∀ g, a g ≠ i →
    α * (∑ h ∈ (univ.filter fun h => a h ≠ i ∧ b h = b g).erase g, t h)
      ≤ ∑ h ∈ Own a i, t h

structure Rule (n : ℕ) where
  run : ∀ m : ℕ, Table n m → Table n m → Allocation n m
  causal : ∀ m p t u g, (∀ i h, h ≤ g → t i h = u i h) →
    run m p t g = run m p u g

def Consistent (r : Rule n) : Prop :=
  ∀ m p t, Predictions p → Valid t → (∀ i, Promise (p i) (t i) 1) →
    ∀ i, EEFX (r.run m p t) i (t i) 1

def Guarantees (r : Rule n) (q α : ℝ) : Prop :=
  ∀ m p t, Predictions p → Valid t → (∀ i, Promise (p i) (t i) q) →
    ∀ i, EEFX (r.run m p t) i (t i) α

def Possible (n : ℕ) (q : ℝ) : Prop :=
  ∃ r : Rule n, Consistent r ∧ ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ Guarantees r q α


-- Any two items taking the same label give a lower bound on own value.
lemma together {m : ℕ} {t : Row m} (ht : ∀ g, 0 ≤ t g)
    {a : Allocation 3 m} {i : Fin 3} {b : Fin m → Fin 2} {g h : Fin m}
    (hg : a g ≠ i) (hne : g ≠ h) (hb : b g = b h) :
    t g ≤ ∑ j ∈ (univ.filter fun j => a j ≠ i ∧ b j = b h).erase h, t j :=
  single_le_sum (fun j _ => ht j) (by simp [hne, hg, hb])

-- If the last item is worth more than the observer's bundle, it stands
-- alone. Deleting any other outside item leaves all other outside value.
lemma isolated {m : ℕ} {t : Row m} (ht : ∀ g, 0 ≤ t g)
    {a : Allocation 3 m} {i : Fin 3} (fair : EEFX a i t 1)
    {l g : Fin m} (hl : a l ≠ i) (hg : a g ≠ i) (hne : g ≠ l)
    (small : ∑ j ∈ Own a i, t j < t l) :
    ∑ j, t j ≤ 2 * (∑ j ∈ Own a i, t j) + t l + t g := by
  obtain ⟨b, h⟩ := fair
  have sep : ∀ j, a j ≠ i → j ≠ l → b j ≠ b l := by
    intro j hj he hb
    have key := together ht (b := b) hl (Ne.symm he) hb.symm
    have hh := h j hj
    rw [one_mul] at hh
    exact small.not_ge (key.trans hh)
  let s := (Own a i)ᶜ
  have ls : l ∈ s := by simp [s, Own, hl]
  have gs : g ∈ s.erase l := by simp [s, Own, hg, hne]
  have eq : (univ.filter fun j => a j ≠ i ∧ b j = b g) = s.erase l := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase, s, mem_compl, Own]
    have hg' := sep g hg hne
    constructor
    · rintro ⟨hj, he⟩
      exact ⟨fun hh => hg' (by rw [← he, hh]), hj⟩
    · rintro ⟨he, hj⟩
      have hj' := sep j hj he
      refine ⟨hj, ?_⟩
      have f : ∀ x y z : Fin 2, x ≠ z → y ≠ z → x = y := by decide
      exact f _ _ _ hj' hg'
  have hh := h g hg
  rw [one_mul, eq] at hh
  linarith only [hh, sum_add_sum_compl (Own a i) t,
    sum_erase_add s t ls, sum_erase_add (s.erase l) t gs]

def predRow (h : ℕ) : Row (h+1) := fun g => (2/3:ℝ)^g.val
def exactRow (h : ℕ) : Row (h+1) := fun g => predRow h (finRotate (h+1) g)
def noisyRow (h : ℕ) : Row (h+1) := fun g => (2/3:ℝ)^(g.val+1)

lemma same {h : ℕ} {g : Fin (h+1)} (ng : g ≠ Fin.last h) :
    exactRow h g = noisyRow h g := by
  unfold exactRow predRow noisyRow
  rw [coe_finRotate_of_ne_last ng]

lemma lastOne (h : ℕ) : exactRow h (Fin.last h) = 1 := by
  unfold exactRow predRow
  rw [finRotate_last]
  simp

lemma total (h : ℕ) : ∑ j, exactRow h j = 3 - 2 * (2/3:ℝ)^h := by
  unfold exactRow
  rw [Equiv.sum_comp]
  unfold predRow
  rw [Fin.sum_univ_eq_sum_range (fun j => (2/3:ℝ)^j)]
  have hs := geom_sum_mul (2/3:ℝ) (h+1)
  rw [pow_succ] at hs
  linarith

lemma even_scaled {h : ℕ} (s : Finset (Fin (h+1))) (hl : Fin.last h ∉ s) :
    ∃ z : ℕ, (∑ j ∈ s, exactRow h j) * 3^h = 2*z := by
  refine ⟨∑ j ∈ s, 2^j.val * 3^(h-(j.val+1)), ?_⟩
  rw [sum_mul, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro g hg
  have ng : g ≠ Fin.last h := fun eq => hl (eq ▸ hg)
  have bound : g.val+1 ≤ h := Fin.val_lt_last ng
  rw [same ng]
  unfold noisyRow
  push_cast
  have e : (3:ℝ)^h = 3^(g.val+1) * 3^(h-(g.val+1)) := by
    rw [← pow_add, Nat.add_sub_of_le bound]
  rw [e, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num)), pow_succ]
  ring

-- With at least two prefix items, 1 - (3/2) delta cannot be a
-- prefix subset sum. Its numerator over 3^h is odd.
lemma parity {h : ℕ} (hh : 2 ≤ h) (s : Finset (Fin (h+1))) (hl : Fin.last h ∉ s)
    (he : 2 * (∑ j ∈ s, exactRow h j) = 2 - 3 * (2/3:ℝ)^h) : False := by
  obtain ⟨z, hz⟩ := even_scaled s hl
  have hp : (2/3:ℝ)^h * 3^h = 2^h := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]
  have hmul := congrArg (· * (3:ℝ)^h) he
  have ha : 4 * (z:ℝ) + 3 * 2^h = 2 * 3^h := by linarith
  have hn : 4 * z + 3 * 2^h = 2 * 3^h := by exact_mod_cast ha
  have hd : 4 ∣ 2^h := pow_dvd_pow 2 hh
  obtain ⟨k, hk⟩ := hd
  have odd : Odd (3^h : ℕ) := Odd.pow (by decide : Odd (3:ℕ))
  obtain ⟨w, hw⟩ := odd
  omega

lemma empty_prefix {h : ℕ} (hh : 2 ≤ h) {a : Allocation 3 (h+1)}
    (fair : ∀ i, EEFX a i (exactRow h) 1) :
    ∀ g, g ≠ Fin.last h → a g ≠ a (Fin.last h) := by
  intro g hg sameOwner
  let l := Fin.last h
  let d : Fin (h+1) := ⟨h-1, by omega⟩
  have nd : d ≠ l := by simp [d, l, Fin.ext_iff]; omega
  let t := exactRow h
  let δ := (2/3:ℝ)^h
  have ht : ∀ j, 0 ≤ t j := fun _ => pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) _
  have tl : t l = 1 := lastOne h
  have td : t d = δ := by
    unfold t
    rw [same nd]
    simp [noisyRow, d, δ, Nat.sub_add_cancel (show 1 ≤ h by omega)]
  have tg : δ ≤ t g := by
    unfold t
    rw [same hg]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Fin.val_lt_last hg)
  have choices : ∀ r s : Fin 3, ∃ i j : Fin 3, r ≠ i ∧ r ≠ j ∧ s ≠ i ∧ i ≠ j := by decide
  obtain ⟨i, j, hi, hj, hdi, hij⟩ := choices (a l) (a d)
  have gi : a g ≠ i := sameOwner.symm ▸ hi
  have gj : a g ≠ j := sameOwner.symm ▸ hj
  let x := ∑ k ∈ Own a i, t k
  let y := ∑ k ∈ Own a j, t k
  have htxy : x + y + t l + t g ≤ ∑ k, t k := by
    have sep : Disjoint (Own a i) (Own a j) := by
      simp only [disjoint_left, Own, mem_filter, mem_univ, true_and]
      exact fun _ h1 h2 => hij (h1.symm.trans h2)
    unfold x y
    rw [← sum_union sep, add_comm _ (t l), ← sum_insert (by simp [Own, hi, hj])]
    rw [add_comm _ (t g), ← sum_insert (by simp [Own, gi, gj, show g ≠ l from hg])]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => ht k)
  have ts : ∑ k, t k = 3 - 2*δ := total h
  have pos : 0 < δ := pow_pos (by norm_num) _
  have gx : x < t l → y ≤ x := by
    intro sm
    have h1 := isolated ht (fair i) hi gi hg sm
    change ∑ k, t k ≤ 2*x + t l + t g at h1
    linarith
  have gy : y < t l → x ≤ y := by
    intro sm
    have h1 := isolated ht (fair j) hj gj hg sm
    change ∑ k, t k ≤ 2*y + t l + t g at h1
    linarith
  have sx : x < t l := by
    by_contra! h1
    have h2 := gy (by linarith)
    linarith
  have hxy := gx sx
  have hyx := gy (by linarith)
  have hd := isolated ht (fair i) hi hdi nd sx
  change ∑ k, t k ≤ 2*x + t l + t d at hd
  apply parity hh (Own a i) (by simp [Own, show a (Fin.last h) ≠ i from hi])
  change 2*x = 2 - 3*δ
  linarith

lemma noise_failure {h : ℕ} (hh : 3 ≤ h) {a : Allocation 3 (h+1)}
    {i : Fin 3} (empty : ∀ g, g ≠ Fin.last h → a g ≠ i)
    {α : ℝ} (pos : 0 < α) (tiny : (2/3:ℝ)^(h+1) < α * (2/3:ℝ)^3) :
    ¬ EEFX a i (noisyRow h) α := by
  rintro ⟨b, fair⟩
  let t := noisyRow h
  have ht : ∀ j, 0 ≤ t j := fun _ => pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) _
  have upper : ∑ g ∈ Own a i, t g ≤ (2/3:ℝ)^(h+1) := by
    have sub : Own a i ⊆ {Fin.last h} := by
      intro g hg
      exact mem_singleton.mpr (by_contra fun ng => empty g ng (mem_filter.mp hg).2)
    have aux := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => ht j)
    rw [sum_singleton] at aux
    exact aux
  have diff (g k : Fin (h+1)) (eg : g.val < 3) (ek : k.val < 3) (ne : g ≠ k) :
      b g ≠ b k := by
    intro eq
    have out (j : Fin (h+1)) (ej : j.val < 3) : a j ≠ i := by
      apply empty
      intro E
      rw [E, Fin.val_last] at ej
      omega
    have hg : (2/3:ℝ)^3 ≤ t g :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) eg
    have both := together ht (out g eg) ne eq
    have lower := mul_le_mul_of_nonneg_left (hg.trans both) pos.le
    exact tiny.not_ge (lower.trans ((fair k (out k ek)).trans upper))
  let x : Fin (h+1) := ⟨0, by omega⟩
  let y : Fin (h+1) := ⟨1, by omega⟩
  let z : Fin (h+1) := ⟨2, by omega⟩
  have pigeon : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a ≠ c → False := by decide
  exact pigeon (b x) (b y) (b z)
    (diff x y (by simp [x]) (by simp [y]) (by simp [x,y,Fin.ext_iff]))
    (diff y z (by simp [y]) (by simp [z]) (by simp [y,z,Fin.ext_iff]))
    (diff x z (by simp [x]) (by simp [z]) (by simp [x,z,Fin.ext_iff]))

/-- Every consistent causal rule fails at the endpoint and above, even for
a fixed common error budget and identical rows. The length depends on α. -/
theorem endpoint (r : Rule 3) (hc : Consistent r) {q α : ℝ} (hq : 3/2 ≤ q)
    (ha : 0 < α) : ¬ Guarantees r q α := by
  intro works
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (2/3:ℝ) < 1)
  let h := k+3
  let p : Table 3 (h+1) := fun _ => predRow h
  let t : Table 3 (h+1) := fun _ => exactRow h
  let u : Table 3 (h+1) := fun _ => noisyRow h
  have hp : Predictions p := by
    intro i
    exact ⟨fun _ => pow_nonneg (by norm_num) _,
      fun _ _ hrs => pow_le_pow_of_le_one (by norm_num) (by norm_num) hrs⟩
  have ht : Valid t := fun _ _ => pow_nonneg (by norm_num) _
  have hu : Valid u := fun _ _ => pow_nonneg (by norm_num) _
  have hex : ∀ i, Promise (p i) (t i) 1 := by
    intro i
    refine ⟨(finRotate (h+1)).symm, fun g => ?_⟩
    simp only [t, p, exactRow, Equiv.apply_symm_apply, one_mul, le_refl, and_self]
  have hno : ∀ i, Promise (p i) (u i) q := by
    intro i
    refine ⟨Equiv.refl _, fun g => ?_⟩
    change (2/3:ℝ)^(g.val+1) ≤ (2/3:ℝ)^g.val ∧
      (2/3:ℝ)^g.val ≤ q * (2/3:ℝ)^(g.val+1)
    have nn : 0 ≤ (2/3:ℝ)^g.val := (hp i).1 g
    rw [pow_succ]
    constructor
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_right hq nn]
  let i := r.run _ p t (Fin.last h)
  have empty : ∀ g, g ≠ Fin.last h → r.run _ p u g ≠ i := by
    intro g ng
    have agree : ∀ j k, k ≤ g → u j k = t j k := by
      intro j k le
      exact (same (Fin.lt_last_iff_ne_last.mp
        (lt_of_le_of_lt le (Fin.lt_last_iff_ne_last.mpr ng)))).symm
    rw [r.causal _ p u t g agree]
    exact empty_prefix (h := h) (by unfold h; omega) (hc _ p t hp ht hex) g ng
  have tiny : (2/3:ℝ)^(h+1) < α * (2/3:ℝ)^3 := by
    have bnd := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3)
      (by norm_num) (show k+3 ≤ h+1 by unfold h; omega)
    rw [pow_add _ k 3] at bnd
    exact lt_of_le_of_lt bnd (mul_lt_mul_of_pos_right hk (by norm_num))
  exact noise_failure (by unfold h; omega) empty ha tiny (works _ p u hp hu hno i)

theorem impossible {q : ℝ} (hq : 3/2 ≤ q) : ¬ Possible 3 q := by
  rintro ⟨r, hc, α, ha, _, ok⟩
  exact endpoint r hc hq ha ok

#print axioms Forecast.endpoint
#print axioms Forecast.impossible
end
end Forecast
