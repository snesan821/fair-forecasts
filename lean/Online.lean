import Endpoint
import Selection
import Mathlib.Data.Finset.Order
import Mathlib.Data.Finset.Max

/- Online picking as an existence theorem on the full tree of inputs.
   The induction invariant counts values above all real thresholds. -/
namespace Forecast.Online
noncomputable section
open Finset
abbrev Bag (m : ℕ) := Finset (Fin m)
variable {m n : ℕ}

def ct (s : Bag m) (v : Row m) (z : ℝ) := (s.filter (fun j => z < v j)).card

def covers (p t : Row m) (w r : Bag m) : Prop := ∀ z, ct r t z ≤ ct w p z

def off (s : Bag m) (a : Allocation n m) (i : Fin n) := s.filter (fun g => a g ≠ i)
def on (s : Bag m) (a : Allocation n m) (i : Fin n) := s.filter (fun g => a g = i)

lemma erase_ct (s : Bag m) (v : Row m) (z : ℝ) {g : Fin m} (hg : g ∈ s) :
    ct (s.erase g) v z + (if z < v g then 1 else 0) = ct s v z := by
  unfold ct
  rw [filter_erase]
  split
  next h =>
    have inn : g ∈ s.filter (fun i => z < v i) := mem_filter.mpr ⟨hg,h⟩
    rw [card_erase_of_mem inn]
    have := card_pos.mpr (show (s.filter (fun i => z < v i)).Nonempty from ⟨g,inn⟩)
    omega
  next h => simp [erase_eq_of_notMem (by simp [h] : g ∉ s.filter fun i => z < v i)]

def Fits (p : Row m) (w : Bag m) (x : ℝ) (g : Fin m) : Prop :=
  g ∈ w ∧ ((∃ j ∈ w, x ≤ p j) → x ≤ p g ∧ ∀ j ∈ w, x ≤ p j → p g ≤ p j)

lemma fit_exists (p : Row m) {w : Bag m} (hw : w.Nonempty) (x : ℝ) :
    ∃ g, Fits p w x g := by
  by_cases h : ∃ j ∈ w, x ≤ p j
  · have good : (w.filter (fun i => x ≤ p i)).Nonempty := by simpa [Finset.Nonempty] using h
    obtain ⟨g,hg,best⟩ := exists_min_image _ p good
    exact ⟨g, (mem_filter.mp hg).1, fun _ =>
      ⟨(mem_filter.mp hg).2, fun j hj v => best j (mem_filter.mpr ⟨hj,v⟩)⟩⟩
  · obtain ⟨g,hg⟩ := hw
    exact ⟨g,hg,fun h' => (h h').elim⟩

lemma fit_preserves {p t : Row m} {w r : Bag m} {g j : Fin m} (hg : g ∈ r)
    (hc : covers p t w r) (fit : Fits p w (t g) j) :
    t g ≤ p j ∧ covers p t (w.erase j) (r.erase g) := by
  have existsFit : ∃ k ∈ w, t g ≤ p k := by
    by_contra! h
    by_cases ew : w.Nonempty
    · obtain ⟨k,hk,best⟩ := exists_max_image w p ew
      have z := hc (p k)
      have zero : ct w p (p k) = 0 := by
        simp [ct, filter_eq_empty_iff]
        exact fun {_} hx => best _ hx
      have pos : 0 < ct r t (p k) := card_pos.mpr ⟨g,mem_filter.mpr ⟨hg,h k hk⟩⟩
      omega
    · have z := hc (t g-1)
      have pos : 0 < ct r t (t g-1) :=
        card_pos.mpr ⟨g,mem_filter.mpr ⟨hg,by linarith⟩⟩
      rw [not_nonempty_iff_eq_empty.mp ew] at z
      exact (pos.not_ge (z.trans (by simp [ct]))).elim
  obtain ⟨le,minimal⟩ := fit.2 existsFit
  refine ⟨le,fun z => ?_⟩
  have h1 := erase_ct r t z hg
  have h2 := erase_ct w p z fit.1
  have h3 := hc z
  by_cases below : z < p j
  · by_cases first : z < t g
    · simp only [first, below, ite_true] at h1 h2
      omega
    simp only [below, ite_true] at h2
    -- When z lies in the matching gap, count at the largest unused value
    -- strictly below t g, or at a point below t g if none exists.
    let b := w.filter fun i => p i < t g
    have aux : ∃ u, u < t g ∧ ∀ i ∈ w, u < p i → z < p i := by
      by_cases hb : b.Nonempty
      · obtain ⟨i,hi,top⟩ := exists_max_image b p hb
        refine ⟨p i,(mem_filter.mp hi).2,fun k hk inc => ?_⟩
        apply below.trans_le (minimal k hk ?_)
        by_contra! h
        exact inc.not_ge (top k (mem_filter.mpr ⟨hk,h⟩))
      · refine ⟨t g-1,by linarith,fun i hi _ => below.trans_le (minimal i hi ?_)⟩
        by_contra! h
        exact hb ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
    obtain ⟨u,hu,range⟩ := aux
    have left : ct r t z < ct r t u := by
      apply card_lt_card
      constructor
      · intro i hi
        obtain ⟨m1,m2⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨m1,(hu.trans_le (le_of_not_gt first)).trans m2⟩
      · intro h
        exact first (mem_filter.mp (h (mem_filter.mpr ⟨hg,hu⟩))).2
    have right : ct w p u ≤ ct w p z := by
      apply card_le_card
      intro i hi
      obtain ⟨m1,m2⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨m1,range i m1 m2⟩
    have := hc u
    omega
  · simp only [below, ite_false] at h2
    omega

def pos (u : Bag m) (j : Fin m) := (u.filter fun a => a ≤ j).card

def enough (p : Row m) (w : Bag m) (z : ℝ) := (w.filter fun k => z ≤ p k).card

def Ready (p : Table n m) (a : Allocation n m) (u : Bag m) (w : Fin n → Bag m) : Prop :=
  (∀ i, (w i).card = u.card) ∧
  ∀ j ∈ u, pos u j ≤ enough (p (a j)) (w (a j)) (p (a j) j)

lemma pick {p : Table n m} {a : Allocation n m} {u : Bag m} {w : Fin n → Bag m}
    (rd : Ready p a u w) (ne : u.Nonempty) {k : Fin n → Fin m} (hk : ∀ i, k i ∈ w i) :
    ∃ j ∈ u, p (a j) j ≤ p (a j) (k (a j)) ∧
      Ready p a (u.erase j) (fun i => (w i).erase (k i)) := by
  let good := u.filter fun j => ct (w (a j)) (p (a j)) (p (a j) (k (a j))) < pos u j
  have active : good.Nonempty := by
    let x := u.max' ne
    have e : pos u x = u.card := by
      rw [pos,filter_true_of_mem (fun i hi => le_max' u i hi)]
    refine ⟨x,mem_filter.mpr ⟨max'_mem _ _, ?_⟩⟩
    rw [e, ← rd.1 (a x)]
    apply card_lt_card
    refine ⟨filter_subset _ _,fun h => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (h (hk (a x)))).2
  let j := good.min' active
  have hj := mem_filter.mp (show j ∈ good from min'_mem _ _)
  refine ⟨j, hj.1, ?_, ?_, ?_⟩
  · by_contra! low
    have sub : enough (p (a j)) (w (a j)) (p (a j) j) ≤
        ct (w (a j)) (p (a j)) (p (a j) (k (a j))) := by
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, low.trans_le (mem_filter.mp hi).2⟩
    exact hj.2.not_ge ((rd.2 j hj.1).trans sub)
  · intro i
    simp only [card_erase_of_mem (hk i), card_erase_of_mem hj.1, rd.1 i]
  · intro x hx
    obtain ⟨diff, live⟩ := mem_erase.mp hx
    have old := rd.2 x live
    let i := a x
    unfold pos enough at *
    rw [filter_erase, filter_erase]
    rcases lt_or_gt_of_ne diff with lt|gt
    · rw [erase_eq_of_notMem (by simp [lt.not_ge] : j ∉ u.filter (fun r => r ≤ x))]
      by_cases mem : p i x ≤ p i (k i)
      · have large : pos u x ≤ ct (w i) (p i) (p i (k i)) := by
          by_contra! bad
          have gx : x ∈ good := mem_filter.mpr ⟨live,bad⟩
          exact lt.not_ge (min'_le good x gx)
        apply large.trans
        apply card_le_card
        intro t ht
        obtain ⟨wt,pt⟩ := mem_filter.mp ht
        exact mem_erase.mpr ⟨fun E => (lt_irrefl _ (show p i (k i) < p i (k i) from
          by simpa only [E] using pt)), mem_filter.mpr ⟨wt,mem.trans pt.le⟩⟩
      · rw [erase_eq_of_notMem (by simp [i] at mem; simp [mem] :
          k (a x) ∉ (w (a x)).filter (fun r => p (a x) x ≤ p (a x) r))]
        exact old
    · rw [card_erase_of_mem (mem_filter.mpr ⟨hj.1, gt.le⟩)]
      exact (Nat.sub_le_sub_right old 1).trans pred_card_le_card_erase

lemma initial {p : Table n m} (hp : Predictions p) (a : Allocation n m) :
    Ready p a univ (fun _ => univ) := by
  refine ⟨fun _ => rfl,fun j _ => card_le_card ?_⟩
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _, (hp (a j)).2 k j (mem_filter.mp hk).2⟩

lemma split_count (v : Row m) (z : ℝ) (a : Allocation n m) (_i : Fin n)
    (r : Bag m) {g : Fin m} (hg : g ∈ r) (P : Fin n → Prop) [DecidablePred P] :
    ct ((r.erase g).filter fun j => P (a j)) v z +
    (if P (a g) ∧ z < v g then 1 else 0) = ct (r.filter fun j => P (a j)) v z := by
  rw [filter_erase]
  by_cases h : P (a g)
  · simp only [h,true_and]
    exact erase_ct _ v z (mem_filter.mpr ⟨hg,h⟩)
  · simp [h]

def Realizes (p : Table n m) (a : Allocation n m) (r u : Bag m)
    (w : Fin n → Bag m) (F : Table n m → Allocation n m) : Prop :=
  (∀ t t' g, g ∈ r → (∀ i h, h ≤ g → t i h = t' i h) → F t g = F t' g) ∧
  ∀ t i, covers (p i) (t i) (w i) r → ∀ z,
    ct (off r (F t) i) (t i) z + ct (on u a i) (p i) z ≤ ct (w i) (p i) z

theorem strategy (p : Table n m) (a : Allocation n m) (r u : Bag m)
    (w : Fin n → Bag m) (cards : r.card = u.card) (rd : Ready p a u w) :
    ∃ F, Realizes p a r u w F := by
  classical
  induction r using Finset.strongInductionOn generalizing u w with
  | _ r ih =>
    by_cases hr : r.Nonempty
    · have hu := card_pos.mp (cards ▸ card_pos.mpr hr : 0 < u.card)
      let g := r.min' hr
      have hg : g ∈ r := min'_mem _ _
      have step (x : Fin n → ℝ) :
          ∃ (k : Fin n → Fin m) (j : Fin m) (G : Table n m → Allocation n m),
            (∀ i, Fits (p i) (w i) (x i) (k i)) ∧
            j ∈ u ∧ p (a j) j ≤ p (a j) (k (a j)) ∧
            Realizes p a (r.erase g) (u.erase j) (fun i => (w i).erase (k i)) G := by
        have non (i : Fin n) : (w i).Nonempty :=
          card_pos.mp ((rd.1 i).symm ▸ card_pos.mpr hu)
        choose k hk using fun i => fit_exists (p i) (non i) (x i)
        obtain ⟨j,hj,ok,next⟩ := pick rd hu (k := k) fun i => (hk i).1
        obtain ⟨G,hG⟩ := ih (r.erase g) (erase_ssubset hg) (u.erase j) _
          (by rw [card_erase_of_mem hg,card_erase_of_mem hj,cards]) next
        exact ⟨k,j,G,hk,hj,ok,hG⟩
      choose k j G fit hj top rest using step
      let obs (t : Table n m) := fun i => t i g
      let F (t : Table n m) (h : Fin m) :=
        if h = g then a (j (obs t)) else G (obs t) t h
      refine ⟨F,?_,?_⟩
      · intro t t' h hh before
        have eq : obs t = obs t' := funext fun i => before i g (min'_le _ _ hh)
        unfold F
        rw [eq]
        split
        · rfl
        next ne => exact (rest _).1 t t' h (mem_erase.mpr ⟨ne,hh⟩) before
      · intro t i hc z
        let x := obs t
        obtain ⟨le,hc'⟩ := fit_preserves hg hc (fit x i)
        have smaller := (rest x).2 t i hc' z
        have agree : off (r.erase g) (G x t) i = off (r.erase g) (F t) i := by
          apply filter_congr
          intro h hh
          simp [F, (mem_erase.mp hh).1, x]
        rw [agree] at smaller
        have one := split_count (t i) z (F t) i r hg (fun k => k ≠ i)
        have two := split_count (p i) z a i u (hj x) (fun k => k = i)
        have three := erase_ct _ (p i) z (fit x i).1
        have current : F t g = a (j x) := by simp [F,x]
        rw [current] at one
        have bound : (if a (j x) ≠ i ∧ z < t i g then 1 else 0) +
            (if a (j x) = i ∧ z < p i (j x) then 1 else 0) ≤
            (if z < p i (k x i) then 1 else 0) := by
          by_cases e : a (j x) = i
          · have h := top x
            rw [e] at h
            simp only [e, ne_eq, not_true_eq_false, false_and, ite_false, true_and, zero_add]
            split_ifs <;> first | omega | linarith
          · simp only [e, ne_eq, not_false_eq_true, true_and, false_and, ite_false, add_zero]
            split_ifs <;> first | omega | linarith
        unfold off on at *
        linarith only [smaller,one,two,three,bound]
    · have hu : u = ∅ := card_eq_zero.mp (cards.symm.trans (card_eq_zero.mpr
        (not_nonempty_iff_eq_empty.mp hr)))
      refine ⟨fun _ => a,fun _ _ _ _ _ => rfl,fun t i _ z => ?_⟩
      simp [off,on,ct,not_nonempty_iff_eq_empty.mp hr,hu]

lemma injection {p t : Row m} {w r : Bag m} (hc : covers p t w r) :
    ∃ d : Fin m → Fin m, Set.InjOn d r ∧ ∀ g ∈ r, d g ∈ w ∧ t g ≤ p (d g) := by
  classical
  induction r using Finset.strongInductionOn generalizing w with
  | _ r ih =>
    by_cases hr : r.Nonempty
    · obtain ⟨g,hg⟩ := hr
      have non : w.Nonempty := by
        have a : 0 < ct r t (t g-1) :=
          card_pos.mpr ⟨g, mem_filter.mpr ⟨hg, by linarith⟩⟩
        obtain ⟨j,hj⟩ := card_pos.mp (a.trans_le (hc (t g-1)))
        exact ⟨j,(mem_filter.mp hj).1⟩
      obtain ⟨j,hj⟩ := fit_exists p non (t g)
      obtain ⟨le,ok⟩ := fit_preserves hg hc hj
      obtain ⟨d,inj,good⟩ := ih _ (erase_ssubset hg) ok
      have sep : ∀ i ∈ r, i ≠ g → d i ≠ j := fun i hi e =>
        (mem_erase.mp (good i (mem_erase.mpr ⟨e,hi⟩)).1).1
      refine ⟨fun i => if i = g then j else d i, ?_, ?_⟩
      · intro x hx y hy
        by_cases e : x = g <;> by_cases f : y = g <;> simp only [e,f,ite_true,ite_false]
        · exact fun _ => trivial
        · exact fun h => (sep y hy f h.symm).elim
        · exact fun h => (sep x hx e h).elim
        · exact fun h => inj (mem_erase.mpr ⟨e,hx⟩) (mem_erase.mpr ⟨f,hy⟩) h
      · intro i hi
        by_cases e : i = g
        · simpa [e] using And.intro hj.1 le
        · have h := good i (mem_erase.mpr ⟨e,hi⟩)
          simpa [e] using And.intro (mem_erase.mp h.1).2 h.2
    · rw [not_nonempty_iff_eq_empty.mp hr]
      exact ⟨id, Function.injective_id.injOn, by simp⟩

lemma predicted_covers {p t : Row m} {q : ℝ} (pr : Promise p t q) :
    covers p t univ univ := by
  obtain ⟨e,h⟩ := pr
  intro z
  unfold ct
  rw [← card_image_of_injective _ e.symm.injective]
  apply card_le_card
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have l := (h (e.symm i)).1
  rw [Equiv.apply_symm_apply] at l
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le l⟩

lemma outside {p : Table n m} {a : Allocation n m}
    {F : Table n m → Allocation n m}
    (hF : Realizes p a univ univ (fun _ => univ) F) {t : Table n m}
    {i : Fin n} {q : ℝ} (pr : Promise (p i) (t i) q) :
    covers (p i) (t i) (Own a i)ᶜ (Own (F t) i)ᶜ := by
  have compl (a : Allocation n m) : (Own a i)ᶜ = off univ a i := by
    ext j
    simp [Own,off]
  rw [compl,compl]
  intro z
  have h := hF.2 t i (predicted_covers pr) z
  have e : ct (on univ a i) (p i) z + ct (off univ a i) (p i) z =
      ct univ (p i) z := by
    unfold on off ct
    rw [filter_filter,filter_filter]
    simpa only [filter_filter, and_comm] using card_filter_add_card_filter_not
      (fun j => a j = i) (s := univ.filter fun j => z < p i j)
  linarith only [h,e]

end
end Forecast.Online
