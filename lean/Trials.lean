import Cuts
namespace Forecast
open Finset Online
noncomputable section
variable {m : ℕ} {p r t : Row m} {s a b d : Bag m} {j k : Fin m}

structure UnitRow (p : Row m) : Prop where
  sorted : Sorted p
  total : val p univ = 3
  small : ∀ i, p i < 1

structure TopTwo (j k : Fin m) : Prop where
  first : ∀ i, j ≤ i
  lt : j < k
  second : ∀ i, i < k → i = j

lemma UnitRow.enough (h : UnitRow p) (s : Bag m) (hs : 1 ≤ val p s) : Good p s :=
  above h.sorted s (by linarith [h.total])

lemma aside (hp : UnitRow p) (T : Trio d a b) (f : Pair p a b)
    (l : val p d < 1)
    (big : val p a ≤ val p d) : Good p d := by
  have total := (T.sum p).trans hp.total
  have hb : 1 < val p b := by linarith
  have cut := f.2.trims hp.sorted
  obtain ⟨ne,x⟩ := f.2.double hp.sorted zero_le_one (fun i _ => (hp.small i).le) hb
  refine ⟨T.witness (trimSmaller hp.sorted big)
    (fun i hi => (cut i hi).trans big), gain hp.sorted hp.total l.le ?_⟩
  intro q u hq he hu
  let g := b.max' ne
  have tops : high p (p g) b = val p b :=
    high_full p _ (fun i hi => hp.sorted.2 _ _ (le_max' b i hi))
  have bound := capHigh hp.sorted hq hu (hp.sorted.1 g)
  rw [min_eq_right (x.trans big),T.1,addVal p T.2,high_add p _ T.2,tops] at bound
  have before : val p b - p g ≤ high p (p g) a := before_val hp.sorted f.2 ne
  nlinarith only [total,big,bound,before,l,hp.sorted.1 g,
    mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr (high_le hp.sorted (p g) a))]

lemma cap_at_first (hp : UnitRow p) (tt : TopTwo j k)
    {q u : ℝ} (_hq : 1 ≤ q) (hu : Bounds p s q u) (g : Fin m) (hg : g ∉ s) :
    val p s - (p j-p g) - (q-1)*(3-val p s-p g) ≤ u := by
  have h := hu.1 (p j) (hp.sorted.1 j)
  have eq : ∑ i, min (p i) (p j) = val p univ :=
    sum_congr rfl fun i _ => min_eq_left (hp.sorted.2 _ _ (tt.first i))
  have out : g ∈ sᶜ := mem_compl.mpr hg
  rw [outside_score,eq,hp.total,← sum_erase_add _ _ out] at h
  have e : val p s + val p sᶜ = 3 := (sum_add_sum_compl _ _).trans hp.total
  have c : ∑ i ∈ (sᶜ).erase g, min (q * p i) (p j) ≤ q * val p ((sᶜ).erase g) := by
    rw [val,mul_sum]
    exact sum_le_sum fun _ _ => min_le_left _ _
  rw [erased p out, show val p sᶜ = 3 - val p s by linarith] at c
  linarith only [h,c,min_le_right (q*p g) (p j)]

lemma missing_top (hp : UnitRow p) (tt : TopTwo j k) (T : Trio d a b)
    (big : val p d < val p a) (hj : j ∉ a)
    (great : val p b - val p a ≤ p j) : Strong p a := by
  intro q u hq he hu
  have g := cap_at_first hp tt hq hu j hj
  have total := (T.sum p).trans hp.total
  have le : 3-val p a-p j ≤ 2*val p a := by linarith
  have delta : (3-2*q)^2/32 ≤ 3-2*q := by nlinarith
  apply (mul_le_mul_of_nonneg_right delta (val_nn hp.sorted a)).trans
  linarith only [g,mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hq)]

structure Hard (p : Row m) (d a : Bag m) (j k : Fin m) : Prop where
  lo : 1/2 < val p a
  hi : val p a < 1
  first : j ∈ a
  second : k ∉ a
  gap : 3*(1-val p a) ≤ p j
  heavy : ∀ i, i ∉ a → i ∉ d → 3*(1-val p a) ≤ p i

lemma trial (hr : UnitRow r) (ht : UnitRow t) (tt : TopTwo j k)
    {e h : Bag m} (T : Trio d e h) (gd : Good p d) (ge : Good p e)
    (ld : val r d < 1) (td : val t d < 1) (th : 1 ≤ val t h) :
    Deal p r t ∨ ∃ a, Hard r d a j k ∧ (Strong r a → Deal p r t) := by
  obtain ⟨a,b,C,f,le⟩ := cutTwo r d
  have tot := (C.sum r).trans hr.total
  have hb : 1 < val r b := by linarith
  rcases le_or_gt (val r a) (val r d) with big|big
  · exact .inl ⟨_,_,_,T.swap.rot.rot,ge,aside hr C f ld big,ht.enough h th⟩
  have close (sa : Strong r a) : Deal p r t := by
    have ga : Good r a :=
      ⟨C.rot.witness (f.2.trims hr.sorted) (trimSmaller hr.sorted big.le),sa⟩
    have total := (C.sum t).trans ht.total
    rcases le_total (val t a) (val t b) with ab|ab
    · exact ⟨_,_,_,C,gd,ga,ht.enough b (by linarith)⟩
    · exact ⟨_,_,_,C.swap,gd,hr.enough b hb.le,ht.enough a (by linarith)⟩
  rcases le_or_gt 1 (val r a) with l|l
  · exact .inl (close (hr.enough a l).2)
  have tr := f.2.trims hr.sorted
  have pos : b.Nonempty := by
    by_contra! e
    rw [e,val,sum_empty] at hb
    linarith
  obtain ⟨g,hg⟩ := pos
  have low : 1/2 < val r a := by linarith [hr.small g,tr g hg]
  have top : val r b - val r a ≤ r j := by
    linarith [tr g hg, hr.sorted.2 j g (tt.first g)]
  by_cases mem : j ∈ a
  · have sep : k ∉ a := fun hk => across hr.sorted C.2 f.1 mem hk tt.lt tt.second
        (by linarith)
    refine .inr ⟨a,⟨low,l,mem,sep,by linarith,?_⟩,close⟩
    intro i na nd
    have bi := ((C.mem i).mp nd).resolve_left na
    linarith [tr i bi]
  · exact .inl (close (missing_top hr tt C big mem top))

lemma hard_rank (hp : UnitRow p) (tt : TopTwo j k) (hard : Hard p d a j k)
    (hr : 1-val p a ≤ p k - 2*p j/3) : Strong p a := by
  intro q u hq he hu
  have c := cap_at_first hp tt hq hu k hard.second
  exact (mul_le_of_le_one_right (div_nonneg (sq_nonneg _) (by norm_num)) hard.hi.le).trans
    (second_rank hq he.le hard.hi.le (hp.small k).le hr c)

lemma hard_cap (hp : UnitRow p) (tt : TopTwo j k) (hard : Hard p d a j k)
    {z : ℝ} (hz : 0 ≤ z) (hr : p k - 2*p j/3 < z)
    (cap : z/2 ≤ score p a (3/2) z) : Strong p a := by
  intro q u hq he hu
  have bound := cap.trans ((scoreMono hp.sorted a he.le).trans (hu.1 z hz))
  have gap : q*p k < p j → p j ≤ u := by
    apply hu.2 j hard.first
    intro i hi
    apply hp.sorted.2
    by_contra! h
    exact hi (by rw [tt.second i h]; exact hard.first)
  exact (mul_le_of_le_one_right (div_nonneg (sq_nonneg _) (by norm_num)) hard.hi.le).trans
    (uniform_choice hq he hard.gap hr bound (deficit hp.sorted hp.total hq hu) gap)

lemma conflict (hr : UnitRow r) (ht : UnitRow t) (tt : TopTwo j k)
    {e h : Bag m} (T : Trio d e h) (gd : Good p d) (ge : Good p e)
    (ld : val r d < 1) (le : val r e < 1) (td : val t d < 1)
    (te : val t e < 1) (th : 1 ≤ val t h) : Deal p r t := by
  rcases trial hr ht tt T gd ge ld td th with done|⟨a,ha,fa⟩
  · exact done
  rcases trial hr ht tt T.rot.swap ge gd le te th with done|⟨b,hb,fb⟩
  · exact done
  let z := min (1-val r a) (1-val r b)
  have za : z ≤ 1-val r a := min_le_left _ _
  have zb : z ≤ 1-val r b := min_le_right _ _
  have nz : 0 ≤ z := le_min (sub_nonneg.mpr ha.hi.le) (sub_nonneg.mpr hb.hi.le)
  rcases le_or_gt z (r k-2*r j/3) with test|test
  · rcases min_le_iff.mp test with hit|hit
    · exact fa (hard_rank hr tt ha hit)
    · exact fb (hard_rank hr tt hb hit)
  have combined := two_caps r hr.sorted.1 a b d e T.rot.rot.2 nz
    (by change z ≤ val r a; linarith [ha.lo])
    (by change z ≤ val r b; linarith [hb.lo])
    (fun i na nd => by linarith [ha.heavy i na nd])
    (fun i nb ne => by linarith [hb.heavy i nb ne])
  rcases le_total (score r a (3/2) z) (score r b (3/2) z) with best|best
  · exact fb (hard_cap hr tt hb nz test (by linarith))
  · exact fa (hard_cap hr tt ha nz test (by linarith))

lemma liked (hr : UnitRow r) (ht : UnitRow t) (tt : TopTwo j k)
    {e h : Bag m} (T : Trio d e h) (gd : Good p d) (ge : Good p e)
    (th : 1 ≤ val t h) : Deal p r t := by
  rcases lt_or_ge (val r d) 1 with ld|ld
  · rcases lt_or_ge (val r e) 1 with le|le
    · have rh : 1 ≤ val r h := by linarith [T.sum r,hr.total]
      rcases lt_or_ge (val t d) 1 with td|td
      · rcases lt_or_ge (val t e) 1 with te|te
        · exact conflict hr ht tt T gd ge ld le td te th
        · exact ⟨_,_,_,T.swap,gd,hr.enough _ rh,ht.enough _ te⟩
      · exact ⟨_,_,_,T.rot,ge,hr.enough _ rh,ht.enough _ td⟩
    · exact ⟨_,_,_,T,gd,hr.enough _ le,ht.enough _ th⟩
  · exact ⟨_,_,_,T.rot.swap,ge,hr.enough _ ld,ht.enough _ th⟩

lemma normalized (hp : UnitRow p) (hr : UnitRow r) (ht : UnitRow t)
    (tt : TopTwo j k) : Deal p r t := by
  obtain ⟨a,b,c,T,A,B,C⟩ := cutThree p
  have ga := divider hp.sorted hp.total hp.small T A B C
  have gb := divider hp.sorted hp.total hp.small T.rot B C A
  have gc := divider hp.sorted hp.total hp.small T.rot.rot C A B
  rcases lt_or_ge (val t a) 1 with la|la
  · rcases lt_or_ge (val t b) 1 with lb|lb
    · exact liked hr ht tt T ga gb (by linarith [T.sum t,ht.total])
    · exact liked hr ht tt T.rot.rot gc ga lb
  · exact liked hr ht tt T.rot gb gc la

def scale (c : ℝ) (p : Row m) : Row m := fun i => c * p i
lemma scale_val (c : ℝ) (p : Row m) (a : Bag m) :
    val (scale c p) a = c * val p a := by rw [val,val,mul_sum]; rfl

lemma scale_score {c : ℝ} (hc : 0 < c) (s : Bag m) (p : Row m) (q x : ℝ) :
    score (scale c p) s q (c*x) = c * score p s q x := by
  rw [outside_score,outside_score,mul_sub,mul_sum,mul_sum]
  unfold scale
  congr 1
  · exact sum_congr rfl fun i _ => (mul_min_of_nonneg _ _ hc.le).symm
  · apply sum_congr rfl
    intro i _
    rw [mul_left_comm q c,mul_min_of_nonneg _ _ hc.le]

lemma unscale {c : ℝ} (hc : 0 < c) (h : Good (scale c p) s) : Good p s := by
  constructor
  · obtain ⟨f,w⟩ := h.1
    refine ⟨f,fun g hg => ?_⟩
    have ww := w g hg
    rw [scale_val,scale_val] at ww
    exact le_of_mul_le_mul_left ww hc
  · intro q u hq he hu
    have l : Bounds (scale c p) s q (c*u) := by
      constructor
      · intro z hz
        obtain ⟨x,hx,eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ z = c*x :=
          ⟨z/c,div_nonneg hz hc.le,(mul_div_cancel₀ z hc.ne').symm⟩
        rw [eq,scale_score hc]
        exact mul_le_mul_of_nonneg_left (hu.1 x hx) hc.le
      · intro j hj v lim gap
        have h' : ∀ i ∉ s, p i ≤ v/c := fun i hi =>
          (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact lim i hi)
        have e : q*(v/c) < p j := by
          rw [← mul_div_assoc, div_lt_iff₀ hc,mul_comm (p j)]
          exact gap
        exact mul_le_mul_of_nonneg_left (hu.2 j hj _ h' e) hc.le
    have ok := h.2 q _ hq he l
    rw [scale_val,mul_left_comm _ c] at ok
    exact le_of_mul_le_mul_left ok hc

lemma rescale (hp : Sorted p) (first : ∀ g, j ≤ g)
    (small : 3*p j < val p univ) : ∃ c : ℝ, 0 < c ∧ UnitRow (scale c p) := by
  have pos : 0 < val p univ := by linarith [hp.1 j]
  let c := 3 / val p univ
  have hc : 0 < c := div_pos (by norm_num) pos
  refine ⟨c,hc,⟨fun i => mul_nonneg hc.le (hp.1 i),
    fun i k ik => mul_le_mul_of_nonneg_left (hp.2 i k ik) hc.le⟩,?_,?_⟩
  · rw [scale_val,div_mul_cancel₀ _ pos.ne']
  · intro i
    change 3 / val p univ * p i < 1
    rw [div_mul_eq_mul_div, div_lt_iff₀ pos]
    linarith [hp.2 _ _ (first i)]

lemma ordered (hp : Sorted p) (hr : Sorted r) (ht : Sorted t)
    (hm : 0 < m) : Deal p r t := by
  let j : Fin m := ⟨0,hm⟩
  have first : ∀ i, j ≤ i := fun i => Nat.zero_le i.val
  rcases le_or_gt (val p univ) (3*p j) with large|small
  · exact giveFirst hp hr ht first large
  rcases le_or_gt (val r univ) (3*r j) with large|smallr
  · exact (giveFirst hr ht hp first large).rot.rot
  rcases le_or_gt (val t univ) (3*t j) with large|smallt
  · exact (giveFirst ht hp hr first large).rot
  have hm2 : 1 < m := by
    by_contra! bad
    have sub : (univ : Bag m) ⊆ {j} := by
      intro i _
      apply mem_singleton.mpr
      apply Fin.ext
      change i.val = 0
      omega
    have e := monoVal hp sub
    rw [singleValue] at e
    linarith [hp.1 j]
  let k : Fin m := ⟨1,hm2⟩
  have tt : TopTwo j k := by
    refine ⟨first, show 0 < (1:ℕ) by decide, fun i h => ?_⟩
    apply Fin.ext
    change i.val = 0
    change i.val < 1 at h
    omega
  obtain ⟨x,hx,X⟩ := rescale hp first small
  obtain ⟨y,hy,Y⟩ := rescale hr first smallr
  obtain ⟨z,hz,Z⟩ := rescale ht first smallt
  obtain ⟨a,b,c,T,A,B,C⟩ := normalized X Y Z tt
  exact ⟨_,_,_,T,unscale hx A,unscale hy B,unscale hz C⟩

theorem offline_three : Offline := by
  intro m p hp
  rcases Nat.eq_zero_or_pos m with e|e
  · subst m
    exact ⟨fun _ => 0,fun i => above (hp i) _ (by simp [Own,val])⟩
  obtain ⟨a,b,c,T,A,B,C⟩ := ordered (p := p 0) (r := p 1) (t := p 2)
    (hp 0) (hp 1) (hp 2) e
  let f : Allocation 3 m := fun g => if g ∈ a then 0 else if g ∈ b then 1 else 2
  have ea : Own f 0 = a := by
    ext g
    by_cases ha : g ∈ a <;> by_cases hb : g ∈ b <;> simp [Own,f,ha,hb]
  have eb : Own f 1 = b := by
    ext g
    have h : g ∈ b → g ∉ a := fun k => (T.mem g).mpr (.inl k)
    by_cases ha : g ∈ a <;> by_cases hb : g ∈ b <;> simp [Own,f,ha,hb]
    tauto
  have ec : Own f 2 = c := by
    ext g
    have h := T.mem g
    have l : g ∈ b → g ∉ c := fun k => disjoint_left.mp T.2 k
    by_cases ha : g ∈ a <;> by_cases hb : g ∈ b <;> simp [Own,f,ha,hb] <;> tauto
  refine ⟨f,fun i => ?_⟩
  have cases3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases cases3 i with rfl|rfl|rfl
  · rwa [ea]
  · rwa [eb]
  · rwa [ec]

end
end Forecast
