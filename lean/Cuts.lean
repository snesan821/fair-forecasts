import Bridge

namespace Forecast
open Finset Online
noncomputable section
variable {m n : ℕ} {p : Row m} {s a b : Bag m}

def Sorted (p : Row m) := (∀ i, 0 ≤ p i) ∧ (∀ i j, i ≤ j → p j ≤ p i)
def Trio (s a b : Bag m) := sᶜ = a ∪ b ∧ Disjoint a b

lemma Trio.mem (t : Trio s a b) (g : Fin m) : g ∉ s ↔ g ∈ a ∨ g ∈ b := by
  rw [← mem_compl,t.1,mem_union]

lemma Trio.swap (t : Trio s a b) : Trio s b a :=
  ⟨t.1.trans (union_comm _ _),t.2.symm⟩

lemma Trio.rot (t : Trio s a b) : Trio a b s := by
  constructor
  · ext g
    rw [mem_compl,mem_union]
    have h := t.mem g
    have z : g ∈ a → g ∉ b := fun h1 => disjoint_left.mp t.2 h1
    tauto
  · exact disjoint_left.mpr fun g hg => (t.mem g).mpr (.inr hg)

lemma addVal {a b : Bag m} (p : Row m) (h : Disjoint a b) :
    val p (a ∪ b) = val p a + val p b := sum_union h

lemma Trio.sum (t : Trio s a b) (p : Row m) :
    val p s + val p a + val p b = val p univ := by
  rw [add_assoc,← addVal p t.2,← t.1]
  exact sum_add_sum_compl s p

lemma val_nn (hp : Sorted p) (a : Bag m) : 0 ≤ val p a := sum_nonneg fun j _ => hp.1 j

lemma monoVal (hp : Sorted p) (sub : a ⊆ b) : val p a ≤ val p b :=
  sum_le_sum_of_subset_of_nonneg sub fun j _ _ => hp.1 j

lemma itemVal (hp : Sorted p) {g : Fin m} (hg : g ∈ a) : p g ≤ val p a :=
  single_le_sum (fun j _ => hp.1 j) hg

lemma erased {g : Fin m} (p : Row m) (hg : g ∈ a) :
    val p (a.erase g) = val p a - p g :=
  eq_sub_of_add_eq (sum_erase_add a p hg)

def Trims (p : Row m) (a : Bag m) (v : ℝ) := ∀ g ∈ a, val p a - p g ≤ v

lemma Trio.witness (t : Trio s a b) (ha : Trims p a (val p s)) (hb : Trims p b (val p s)) :
    Witness p s := by
  let f : Fin m → Fin 2 := fun i => if i ∈ a then 0 else 1
  refine ⟨f,fun g hg => ?_⟩
  rw [t.1]
  rcases (t.mem g).mp hg with h|h
  · have eq : (a ∪ b).filter (fun j => f j = f g) = a := by
      ext j
      simp [f,h]
    rw [eq,erased p h]
    exact ha g h
  · have ng := disjoint_left.mp t.2.symm h
    have eq : (a ∪ b).filter (fun j => f j = f g) = b := by
      ext j
      have nb : j ∈ b → j ∉ a := fun h1 => disjoint_left.mp t.2.symm h1
      simp [f,ng]
      tauto
    rw [eq,erased p h]
    exact hb g h

def before (a : Bag m) (g : Fin m) := a.filter fun j => j < g

def Follows (p : Row m) (a b : Bag m) :=
  ∀ g ∈ a, val p (before a g) ≤ val p (before b g)

def Pair (p : Row m) (a b : Bag m) := Follows p a b ∧ Follows p b a

-- All cuts are on a subset of an ordered row. Insert the last rank into
-- a least-loaded bin of the already cut prefix.
theorem cut (p : Row m) (w : Bag m) (n : ℕ) [NeZero n] :
    ∃ f : Allocation n m, ∀ i j, Follows p (on w f i) (on w f j) := by
  classical
  induction w using Finset.strongInductionOn with
  | _ w ih =>
    by_cases hw : w.Nonempty
    · let g := w.max' hw
      have hg : g ∈ w := max'_mem _ _
      obtain ⟨f,hf⟩ := ih _ (erase_ssubset hg)
      obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => val p (on (w.erase g) f i))
        (univ_nonempty (α := Fin n))
      let u : Allocation n m := fun x => if x = g then i else f x
      refine ⟨u,fun j k x hx => ?_⟩
      obtain ⟨wx,ux⟩ := mem_filter.mp hx
      have le : x ≤ g := le_max' _ _ wx
      have eq (j : Fin n) : before (on w u j) x = before (on (w.erase g) f j) x := by
        ext y
        by_cases hy : y = g
        · simp [before,hy,le.not_gt]
        · simp [before,on,hy,u]
      rw [eq, eq]
      by_cases e : x = g
      · subst x
        have same : i = j := by simpa [u] using ux
        rw [← same]
        have erase (j : Fin n) : before (on (w.erase g) f j) g = on (w.erase g) f j := by
          apply filter_true_of_mem
          intro y hy
          obtain ⟨ne,mem⟩ := mem_erase.mp (mem_filter.mp hy).1
          exact lt_of_le_of_ne (le_max' w y mem) ne
        rw [erase,erase]
        exact hi k (mem_univ _)
      · exact hf j k x (mem_filter.mpr ⟨mem_erase.mpr ⟨e,wx⟩, by simpa [u,e] using ux⟩)
    · exact ⟨fun _ => 0,fun i j g hg => (hw ⟨g,(mem_filter.mp hg).1⟩).elim⟩

lemma cutTwo (p : Row m) (s : Bag m) :
    ∃ a b, Trio s a b ∧ Pair p a b ∧ val p a ≤ val p b := by
  obtain ⟨f,h⟩ := cut p sᶜ 2
  have t : Trio s (on sᶜ f 0) (on sᶜ f 1) := by
    constructor
    · ext g
      have d : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases d (f g) with e|e <;> simp [on,e]
    · exact disjoint_left.mpr fun g a b =>
        (by decide : (0 : Fin 2) ≠ 1) ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  rcases le_total (val p (on sᶜ f 0)) (val p (on sᶜ f 1)) with l|l
  · exact ⟨_,_,t,⟨h _ _,h _ _⟩,l⟩
  · exact ⟨_,_,t.swap,⟨h _ _,h _ _⟩,l⟩

lemma cutThree (p : Row m) :
    ∃ a b c, Trio a b c ∧ Pair p a b ∧ Pair p b c ∧ Pair p c a := by
  obtain ⟨f,h⟩ := cut p univ 3
  refine ⟨Own f 0,Own f 1,Own f 2,?_,⟨h _ _,h _ _⟩,⟨h _ _,h _ _⟩,⟨h _ _,h _ _⟩⟩
  constructor
  · ext g
    have d : ∀ i : Fin 3, i ≠ 0 ↔ i = 1 ∨ i = 2 := by decide
    simpa [Own] using d (f g)
  · exact disjoint_left.mpr fun g a b =>
      (by decide : (1 : Fin 3) ≠ 2) ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)

def high (p : Row m) (x : ℝ) (s : Bag m) : ℝ := val p (s.filter fun j => x ≤ p j)
lemma high_nn (hp : Sorted p) (x : ℝ) (s : Bag m) : 0 ≤ high p x s := val_nn hp _
lemma high_le (hp : Sorted p) (x : ℝ) (s : Bag m) : high p x s ≤ val p s :=
  monoVal hp (filter_subset _ _)

lemma high_add (p : Row m) (x : ℝ) (d : Disjoint a b) :
    high p x (a ∪ b) = high p x a + high p x b := by
  unfold high
  rw [filter_union]
  exact addVal p (d.mono (filter_subset _ _) (filter_subset _ _))

lemma high_full (p : Row m) (x : ℝ) (h : ∀ i ∈ a, x ≤ p i) : high p x a = val p a :=
  congrArg _ (filter_true_of_mem h)

lemma high_item (hp : Sorted p) {g : Fin m} (hg : g ∈ a) :
    p g ≤ high p (p g) a := itemVal hp (mem_filter.mpr ⟨hg,le_rfl⟩)

lemma before_val (hp : Sorted p) (f : Follows p a b) (ne : a.Nonempty) :
    val p a - p (a.max' ne) ≤ high p (p (a.max' ne)) b := by
  have eq : before a (a.max' ne) = a.erase (a.max' ne) := by
    ext j
    simp only [before,mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.2.ne,h.1⟩,fun h => ⟨h.2,lt_of_le_of_ne (le_max' _ _ h.2) h.1⟩⟩
  have h := f _ (max'_mem _ ne)
  rw [eq,erased p (max'_mem a ne)] at h
  apply h.trans
  apply monoVal hp
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1, hp.2 i _ (mem_filter.mp hi).2.le⟩

lemma Follows.trims (f : Follows p a b) (hp : Sorted p) : Trims p a (val p b) := by
  intro j hj
  have ne : a.Nonempty := ⟨j,hj⟩
  have small := hp.2 _ _ (le_max' a j hj)
  exact (sub_le_sub_left small _).trans ((before_val hp f ne).trans (high_le hp _ _))

lemma Follows.double (f : Follows p a b) (hp : Sorted p) {z : ℝ}
    (pos : 0 ≤ z) (limit : ∀ g ∈ a, p g ≤ z) (l : z < val p a) :
    ∃ ne : a.Nonempty, p (a.max' ne) ≤ val p b := by
  have someItem : ∃ g ∈ a, g ≠ (if h : a.Nonempty then a.max' h else g) := by
    by_contra! no
    by_cases h : a.Nonempty
    · have sub : a ⊆ {a.max' h} := by
        intro g hg
        simpa [h] using no g hg
      have e := monoVal hp sub
      simp only [val,sum_singleton] at e
      exact l.not_ge (e.trans (limit _ (max'_mem _ _)))
    · rw [not_nonempty_iff_eq_empty.mp h,val,sum_empty] at l
      exact l.not_ge pos
  obtain ⟨g,hg,ne⟩ := someItem
  have na : a.Nonempty := ⟨g,hg⟩
  have diff : g ≠ a.max' na := by simpa [na] using ne
  refine ⟨na, ?_⟩
  have t := itemVal hp (mem_erase.mpr ⟨diff,hg⟩ : g ∈ a.erase (a.max' na))
  rw [erased p (max'_mem _ _)] at t
  exact (hp.2 _ _ (le_max' a _ hg)).trans (t.trans (f.trims hp _ (max'_mem a na)))

lemma across (hp : Sorted p) (d : Disjoint a b) (f : Follows p a b) {j k : Fin m}
    (hj : j ∈ a) (hk : k ∈ a) (lt : j < k) (front : ∀ g, g < k → g = j)
    (pos : 0 < p j) : False := by
  have h := f k hk
  have sub : before b k = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro g hg t
    exact disjoint_left.mp d hj ((front g t) ▸ hg)
  simp only [sub,val,sum_empty] at h
  exact pos.not_ge ((itemVal hp (mem_filter.mpr ⟨hj,lt⟩ : j ∈ before a k)).trans h)

lemma capHigh {q u : ℝ} (hp : Sorted p) (hq : 1 ≤ q) (hu : Bounds p s q u)
    {x : ℝ} (hx : 0 ≤ x) :
    min (val p s) x - (q-1)*(val p sᶜ - high p x sᶜ) ≤ u := by
  have h := hu.1 x hx
  rw [outside_score,← sum_add_sum_compl s] at h
  have own : min (val p s) x ≤ ∑ i ∈ s, min (p i) x := by
    apply (capped p (hp.1) s (le_min (val_nn hp s) hx) (min_le_left _ _)).trans
    exact sum_le_sum fun i _ => min_le_min_left _ (min_le_right _ _)
  have est : ∑ i ∈ sᶜ, min (q*p i) x ≤ (∑ i ∈ sᶜ, min (p i) x) +
      (q-1)*(val p sᶜ-high p x sᶜ) := by
    unfold high val
    rw [sum_filter,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases l : x ≤ p i
    · simp [l,min_eq_right
        (l.trans (le_mul_of_one_le_left (hp.1 i) hq))]
    · simp only [l,ite_false,min_eq_left (le_of_not_ge l)]
      linarith [min_le_left (q*p i) x]
  linarith

lemma above (hp : Sorted p) (s : Bag m)
    (l : val p univ ≤ 3 * val p s) : Good p s := by
  obtain ⟨a,b,t,f,le⟩ := cutTwo p s
  constructor
  · apply t.witness
    · intro g hg
      linarith [t.sum p,hp.1 g]
    · intro g hg
      have tr := f.2.trims hp g hg
      linarith [t.sum p,hp.1 g]
  · intro q u hq he hu
    have low := full hp.1 hq hu
    have e : val p s + val p sᶜ = val p univ := sum_add_sum_compl _ _
    have nn := val_nn hp s
    have delta : (3-2*q)^2/32 ≤ 3-2*q := by nlinarith
    exact (mul_le_mul_of_nonneg_right delta nn).trans (by
      nlinarith only [low,mul_nonneg (sub_nonneg.mpr hq)
        (show 0 ≤ 2 * val p s - val p sᶜ by linarith)])

lemma scoreMono {q Q x : ℝ} (hp : Sorted p) (s : Bag m) (le : q ≤ Q) :
    score p s Q x ≤ score p s q x := by
  rw [outside_score, outside_score]
  exact sub_le_sub_left (sum_le_sum fun i _ =>
    min_le_min_right x (mul_le_mul_of_nonneg_right le (hp.1 i))) _

lemma deficit {q u : ℝ} (hp : Sorted p) (tot : val p univ = 3)
    (hq : 1 ≤ q) (hu : Bounds p s q u) :
    3-2*q-q*(1-val p s) ≤ u := by
  have e : val p s + val p sᶜ = 3 := (sum_add_sum_compl _ _).trans tot
  have f := full hp.1 hq hu
  rw [show val p sᶜ = 3 - val p s by linarith] at f
  linarith

lemma gain (hp : Sorted p) (tot : val p univ = 3) (le : val p s ≤ 1)
    (est : ∀ q u : ℝ, 1 ≤ q → q < 3/2 → Bounds p s q u → 3*(1-val p s)/4 ≤ u) :
    Strong p s := by
  intro q u hq he hu
  apply (mul_le_of_le_one_right (by exact div_nonneg (sq_nonneg _) (by norm_num)) le).trans
  have h1 := deficit hp tot hq hu
  have h2 := est q u hq he hu
  nlinarith [mul_nonneg (show 0 ≤ 3-2*q by linarith) (sub_nonneg.mpr le)]

lemma divider (hp : Sorted p) (tot : val p univ = 3) (lt : ∀ j, p j < 1)
    (t : Trio s a b) (ps : Pair p s a) (pa : Pair p a b) (pb : Pair p b s) :
    Good p s := by
  have single (a b : Bag m) (t : Trio s a b)
      (f : Follows p b s) (g : Follows p b a) (hs : val p s < 1)
      (le : val p a ≤ val p b) : Strong p s := by
    have total := t.sum p
    have big : 1 < val p b := by linarith
    obtain ⟨ne,small⟩ := f.double hp zero_le_one (fun j _ => (lt j).le) big
    let k := b.max' ne
    have tops : high p (p k) b = val p b :=
      high_full p _ (fun j hj => hp.2 _ _ (le_max' b j hj))
    apply gain hp tot hs.le
    intro q u hq he hu
    have h := capHigh hp hq hu (hp.1 k)
    rw [min_eq_right small,t.1,addVal p t.2,high_add p _ t.2,tops] at h
    have hb : val p b - p k ≤ high p (p k) a := before_val hp g ne
    -- Only later ranks outside s can cost anything. For the three-way cut
    -- we also need the lower bound on s before the last item of b.
    have st : val p b - p k ≤ high p (p k) s := before_val hp f ne
    have cl := high_le hp (p k) s
    have ca := high_le hp (p k) a
    nlinarith only [total,tot,le,h,hb,st,cl,ca,
      mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr ca)]
  refine ⟨t.witness (ps.2.trims hp) (pb.1.trims hp), ?_⟩
  rcases lt_or_ge (val p s) 1 with h|h
  · rcases le_total (val p a) (val p b) with l|l
    · exact single a b t pb.1 pa.2 h l
    · exact single b a t.swap ps.2 pa.1 h l
  · exact (above hp s (by linarith)).2

lemma trimSmaller (hp : Sorted p) {v : ℝ} (le : val p a ≤ v) : Trims p a v := by
  intro j _
  exact (sub_le_self _ (hp.1 j)).trans le

lemma singleValue (p : Row m) (g : Fin m) : val p {g} = p g := by simp [val]

lemma leading {g : Fin m} (hp : Sorted p) (big : ∀ j, p j ≤ p g)
    (t : Trio a {g} b) (f : Trims p b (val p a)) : Good p a := by
  have nn := val_nn hp a
  refine ⟨t.witness ?_ f, ?_⟩
  · intro j hj
    rw [mem_singleton.mp hj,singleValue]
    linarith
  intro q u hq he hu
  let z := (3-2*q)/2 * val p a
  have nz : 0 ≤ z := mul_nonneg (by linarith) nn
  have zv : z ≤ val p a := mul_le_of_le_one_left nn (by linarith)
  have target : (3-2*q)^2/32 * val p a ≤ z :=
    mul_le_mul_of_nonneg_right (by nlinarith) nn
  apply target.trans
  rcases le_or_gt (val p b - val p a) z with l|l
  · have charge : val p {g} - high p (val p a) {g} ≤ val p a := by
      rcases le_total (val p a) (p g) with z1|z1
      · rw [high_full p _ (fun j hj => by rw [mem_singleton.mp hj]; exact z1)]
        linarith
      · rw [singleValue]
        linarith [high_nn hp (val p a) {g}]
    have highBound := capHigh hp hq hu nn
    rw [min_self,t.1,addVal p t.2,high_add p _ t.2] at highBound
    have aux : val p {g}+val p b-(high p (val p a) {g}+high p (val p a) b)
        ≤ 2*val p a + z := by linarith [high_nn hp (val p a) b]
    have hmul := mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr hq)
    have dz : 2*z = (3-2*q)*val p a := by unfold z; ring
    nlinarith only [highBound,hmul,dz,mul_nonneg (show 0 ≤ 2-q by linarith) nz]
  · have large : ∀ j ∈ b, z ≤ p j := fun j hj => by linarith [f j hj]
    have ne : b.Nonempty := by
      by_contra! h
      rw [h,val,sum_empty] at l
      linarith
    obtain ⟨j,hj⟩ := ne
    have head := (large j hj).trans (big j)
    have c := capHigh hp hq hu nz
    rw [min_eq_right zv,high_full p _ (by
      intro i hi
      rw [t.1] at hi
      rcases mem_union.mp hi with h|h
      · rw [mem_singleton.mp h]; exact head
      · exact large i h)] at c
    simpa using c

def Deal (p r t : Row m) : Prop :=
  ∃ a b c, Trio a b c ∧ Good p a ∧ Good r b ∧ Good t c

variable {r t : Row m}
lemma Deal.swap (h : Deal p r t) : Deal p t r := by
  obtain ⟨a,b,c,T,A,B,C⟩ := h
  exact ⟨_,_,_,T.swap,A,C,B⟩

lemma Deal.rot (h : Deal p r t) : Deal r t p := by
  obtain ⟨a,b,c,T,A,B,C⟩ := h
  exact ⟨_,_,_,T.rot,B,C,A⟩

lemma giveFirst (hp : Sorted p) (hr : Sorted r) (ht : Sorted t) {g : Fin m}
    (first : ∀ j, g ≤ j) (large : val p univ ≤ 3*p g) : Deal p r t := by
  obtain ⟨a,b,T,f,_⟩ := cutTwo r {g}
  have G := above hp {g} (by rwa [singleValue])
  rcases le_total (val t a) (val t b) with l|l
  · exact ⟨_,_,_,T,G,leading hr (fun i => hr.2 _ _ (first i)) T.rot.swap (f.2.trims hr),
      leading ht (fun i => ht.2 _ _ (first i)) T.rot.rot (trimSmaller ht l)⟩
  · exact ⟨_,_,_,T.swap,G,leading hr (fun i => hr.2 _ _ (first i)) T.rot.rot (f.1.trims hr),
      leading ht (fun i => ht.2 _ _ (first i)) T.rot.swap (trimSmaller ht l)⟩

end
end Forecast
