import TernarySeptic.Catalecticant

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic

-- Termination of the descent on the degree of the operator.
-- The geometric construction of the smaller state is a separate obligation.
theorem no_degree_descent {A : ℕ → Prop}
    (step : ∀ n, A n → ∃ m, m < n ∧ A m) :
    ∀ n, ¬ A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨m, hm, ha⟩ := step n hn
    exact ih m hm ha

-- A positive-dimensional base locus must supply a nonzero operator
-- at every point. If all such operators have a common positive-degree
-- divisor, removing it must strictly decrease the operator degree.
-- This lemma is the termination step, not the geometric divisibility proof.
theorem base_locus_descent_termination {State : Type*}
    (degree : State → ℕ) (bad : State → Prop)
    (step : ∀ s, bad s → ∃ t, degree t < degree s ∧ bad t)
    (s : State) : ¬ bad s := by
  have h := no_degree_descent
    (A := fun n => ∃ t : State, degree t = n ∧ bad t)
    (by
      intro n hn
      obtain ⟨t, ht, hb⟩ := hn
      obtain ⟨u, hu, hbu⟩ := step t hb
      exact ⟨degree u, ht ▸ hu, u, rfl, hbu⟩)
  intro hs
  exact h (degree s) ⟨s, rfl, hs⟩


-- Scalar comparison on distinct points of a hypothetical base curve.
-- The density hypothesis expresses that deleting one point does not
-- change the vanishing ideal of the curve.
theorem curve_operator_vanishes {P : Type*}
    (curve : Set P) (eval : P → P → ℂ) (power : P → Polynomial)
    (commute : ∀ p ∈ curve, ∀ q ∈ curve,
      eval p q • power q = eval q p • power p)
    (independent : ∀ p ∈ curve, ∀ q ∈ curve, p ≠ q →
      LinearIndependent ℂ (fun i : Fin 2 => if i = 0 then power q else power p))
    (density : ∀ p ∈ curve,
      (∀ q ∈ curve, q ≠ p → eval p q = 0) →
      ∀ q ∈ curve, eval p q = 0) :
    ∀ p ∈ curve, ∀ q ∈ curve, eval p q = 0 := by
  intro p hp
  apply density p hp
  intro q hq hqp
  exact (independent_power_coefficients
    (independent p hp q hq (Ne.symm hqp))
    (eval p q) (eval q p) (commute p hp q hq)).1

-- Once the defining equation is known to generate the vanishing ideal,
-- the scalar comparison gives the common divisor.
theorem curve_operator_common_divisor {P : Type*}
    (curve : Set P) (D : P → Polynomial) (f : Polynomial)
    (eval : Polynomial → P → ℂ)
    (vanishes : ∀ p ∈ curve, ∀ q ∈ curve, eval (D p) q = 0)
    (principal : ∀ g : Polynomial,
      (∀ q ∈ curve, eval g q = 0) → f ∣ g) :
    ∀ p ∈ curve, f ∣ D p := by
  intro p hp
  exact principal (D p) (vanishes p hp)

end TernarySeptic
