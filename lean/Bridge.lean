import Online

namespace Forecast
noncomputable section
open Finset Online
variable {m : ℕ}

def val (p : Row m) (s : Bag m) : ℝ := ∑ g ∈ s, p g

def Witness (p : Row m) (s : Bag m) : Prop :=
  ∃ b : Fin m → Fin 2, ∀ g ∉ s,
    val p (((sᶜ).filter fun j => b j = b g).erase g) ≤ val p s

def Bounds (p : Row m) (s : Bag m) (q u : ℝ) : Prop :=
  (∀ z : ℝ, 0 ≤ z → score p s q z ≤ u) ∧
  (∀ j ∈ s, ∀ v : ℝ, (∀ k ∉ s, p k ≤ v) → q*v < p j → p j ≤ u)

def Strong (p : Row m) (s : Bag m) : Prop :=
  ∀ q u : ℝ, 1 ≤ q → q < 3/2 → Bounds p s q u →
    (3-2*q)^2/32 * val p s ≤ u

def Good (p : Row m) (s : Bag m) := Witness p s ∧ Strong p s

def Offline : Prop := ∀ m (p : Table 3 m), Predictions p →
  ∃ a : Allocation 3 m, ∀ i, Good (p i) (Own a i)

def Positive : Prop := ∃ r : Rule 3, Consistent r ∧
  (∀ m p t, Predictions p → Valid t → ∀ i, Promise (p i) (t i) 1 →
     EEFX (r.run m p t) i (t i) 1) ∧
  ∀ q : ℝ, 1 ≤ q → q < 3/2 → ∀ m p t, Predictions p → Valid t →
    ∀ i, Promise (p i) (t i) q → EEFX (r.run m p t) i (t i) ((3-2*q)^2/(32*q))

lemma sub_sum {f g : Row m} {s u : Bag m} (nn : ∀ j, 0 ≤ g j)
    {d : Fin m → Fin m} (inj : Set.InjOn d s) (image : ∀ j ∈ s, d j ∈ u)
    (le : ∀ i ∈ s, f i ≤ g (d i)) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ u, g i := by
  have sub : s.image d ⊆ u := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact image i hi
  have h := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nn j)
  rw [sum_image inj] at h
  exact (sum_le_sum le).trans h

lemma get_bounds {p t : Row m} {s r : Bag m} {q : ℝ}
    (hp : ∀ j, 0 ≤ p j) (ht : ∀ j, 0 ≤ t j) (hq : 0 ≤ q)
    (pr : Promise p t q) (co : covers p t sᶜ rᶜ) :
    Bounds p s q (q * val t r) := by
  obtain ⟨d,inj,out⟩ := injection co
  obtain ⟨e,he⟩ := pr
  constructor
  · intro z hz
    have whole : ∑ i, min (p i) z ≤ ∑ i, min (q*t i) z := by
      rw [← Equiv.sum_comp e (fun i => min (q*t i) z)]
      exact sum_le_sum fun i _ => min_le_min_right z (he i).2
    have a : ∑ i ∈ r, min (q*t i) z ≤ ∑ i ∈ r, q*t i :=
      sum_le_sum fun _ _ => min_le_left _ _
    have b : ∑ i ∈ rᶜ, min (q*t i) z ≤ ∑ i ∈ sᶜ, min (q*p i) z :=
      sub_sum (fun j => le_min (mul_nonneg hq (hp j)) hz) inj (fun i hi => (out i hi).1)
        (fun i hi => min_le_min_right z (mul_le_mul_of_nonneg_left (out i hi).2 hq))
    rw [← sum_add_sum_compl r (fun i => min (q*t i) z)] at whole
    rw [outside_score,val,mul_sum]
    linarith
  · intro j _ v h gap
    have inside : e j ∈ r := by
      by_contra bad
      obtain ⟨s1,s2⟩ := out (e j) (mem_compl.mpr bad)
      exact gap.not_ge ((he j).2.trans (mul_le_mul_of_nonneg_left
        (s2.trans (h _ (mem_compl.mp s1))) hq))
    exact (he j).2.trans (mul_le_mul_of_nonneg_left
      (single_le_sum (fun k _ => ht k) inside) hq)

lemma transport {p t : Row m} {s : Bag m} {a : Allocation 3 m} {i : Fin 3}
    {α : ℝ} (hα : 0 ≤ α) (hp : ∀ j, 0 ≤ p j) (w : Witness p s)
    (co : covers p t sᶜ (Own a i)ᶜ) (le : α * val p s ≤ val t (Own a i)) :
    EEFX a i t α := by
  obtain ⟨d,inj,out⟩ := injection co
  obtain ⟨b,hb⟩ := w
  refine ⟨fun g => b (d g),fun g hg => ?_⟩
  have og : g ∈ (Own a i)ᶜ := by simp [Own,hg]
  have dg := mem_compl.mp (out g og).1
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ (hb (d g) dg)) hα) le
  apply sub_sum (d := d) hp
  · apply inj.mono
    intro j hj
    have h := (mem_filter.mp (mem_erase.mp hj).2).2.1
    show j ∈ (Own a i)ᶜ
    simp [Own,h]
  · intro j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hj
    have oj : j ∈ (Own a i)ᶜ := by simp [Own,h1]
    exact mem_erase.mpr ⟨fun eq => ne (inj oj og eq),mem_filter.mpr ⟨(out j oj).1,h2⟩⟩
  · intro j hj
    have h := (mem_filter.mp (mem_erase.mp hj).2).2.1
    exact (out j (by simp [Own,h])).2

lemma full {p : Row m} {s : Bag m} {q u : ℝ} (hp : ∀ j, 0 ≤ p j)
    (_hq : 1 ≤ q) (h : Bounds p s q u) :
    val p s - (q-1) * val p sᶜ ≤ u := by
  let z := val p univ
  have nz : 0 ≤ z := sum_nonneg fun i _ => hp i
  have eq : ∑ i, min (p i) z = ∑ i, p i := by
    refine sum_congr rfl fun i hi => min_eq_left ?_
    exact single_le_sum (fun j _ => hp j) hi
  have l := h.1 z nz
  rw [outside_score,eq,← sum_add_sum_compl s] at l
  have h' : ∑ i ∈ sᶜ, min (q*p i) z ≤ q * ∑ i ∈ sᶜ, p i := by
    rw [mul_sum]
    exact sum_le_sum fun _ _ => min_le_left _ _
  unfold val
  linarith

lemma lift_offline (h : Offline) : Positive := by
  classical
  have existsRule (m : ℕ) (p : Table 3 m) :
      ∃ F : Table 3 m → Allocation 3 m,
        (∀ t t' g, (∀ i h, h ≤ g → t i h = t' i h) → F t g = F t' g) ∧
        (Predictions p → ∀ t, Valid t → ∀ i q, 1 ≤ q → q < 3/2 →
          Promise (p i) (t i) q → (q = 1 → EEFX (F t) i (t i) 1) ∧
          EEFX (F t) i (t i) ((3-2*q)^2/(32*q))) := by
    by_cases hp : Predictions p
    · obtain ⟨a,good⟩ := h m p hp
      obtain ⟨F,hF⟩ := strategy p a univ univ _ rfl (initial hp a)
      refine ⟨F,fun t t' g => hF.1 t t' g (mem_univ _),fun _ t ht i q hq he pr => ?_⟩
      have co := outside hF pr
      have pos : 0 < q := by linarith
      have hb := get_bounds (hp i).1 (ht i) pos.le pr co
      constructor
      · intro hq1
        subst q
        apply transport zero_le_one (hp i).1 (good i).1 co
        simpa using full (hp i).1 le_rfl hb
      · apply transport (div_nonneg (sq_nonneg _) (by linarith)) (hp i).1 (good i).1 co
        rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < 32*q)]
        linarith only [(good i).2 q _ hq he hb]
    · exact ⟨fun _ _ => 0,fun _ _ _ _ => rfl,fun h' => (hp h').elim⟩
  choose run caus prop using existsRule
  exact ⟨⟨run,caus⟩,fun m p t hp ht hpr i =>
    (prop m p hp t ht i 1 le_rfl (by norm_num) (hpr i)).1 rfl,
    fun m p t hp ht i pr => (prop m p hp t ht i 1 le_rfl (by norm_num) pr).1 rfl,
    fun q hq he m p t hp ht i hpr => (prop m p hp t ht i q hq he hpr).2⟩

#print axioms Forecast.lift_offline
end
end Forecast
