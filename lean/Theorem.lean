import Trials

namespace Forecast

/-- One causal rule, chosen before the error budget. The guarantee
applies individually, even if other people's predictions are arbitrary. -/
theorem three_person :
    ∃ r : Rule 3, Consistent r ∧
      (∀ m p t, Predictions p → Valid t → ∀ i, Promise (p i) (t i) 1 →
        EEFX (r.run m p t) i (t i) 1) ∧
      ∀ q : ℝ, 1 ≤ q → q < 3/2 → ∀ m p t, Predictions p → Valid t →
        ∀ i, Promise (p i) (t i) q → EEFX (r.run m p t) i (t i) ((3-2*q)^2/(32*q)) :=
  lift_offline offline_three

/-- The exact threshold in the common-budget formulation. -/
theorem threshold (q : ℝ) (hq : 1 ≤ q) : Possible 3 q ↔ q < 3/2 := by
  constructor
  · exact fun h => lt_of_not_ge fun he => impossible he h
  · intro he
    obtain ⟨r,hc,_,h⟩ := three_person
    refine ⟨r,hc,(3-2*q)^2/(32*q),?_,?_,?_⟩
    · exact div_pos (pow_pos (by linarith) _) (by linarith)
    · rw [div_le_iff₀ (by linarith : 0 < 32*q)]
      nlinarith
    · exact fun m p t hp ht pr i => h q hq he m p t hp ht i (pr i)

#print axioms Forecast.three_person
#print axioms Forecast.threshold
end Forecast
