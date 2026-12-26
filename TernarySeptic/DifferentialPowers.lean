import TernarySeptic.Differential

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic

open scoped BigOperators

noncomputable section

theorem partial_linearForm (i : Fin 3) (a : Fin 3 → ℂ) :
    coordinateDerivative i (linearForm a) = MvPolynomial.C (a i) := by
  classical
  unfold coordinateDerivative linearForm
  rw [map_sum]
  simp [MvPolynomial.pderiv_X, Pi.single_apply]

theorem partial_linearForm_pow (i : Fin 3) (a : Fin 3 → ℂ) (n : ℕ) :
    coordinateDerivative i (linearForm a ^ n) =
      (n : Polynomial) * linearForm a ^ (n - 1) * MvPolynomial.C (a i) := by
  change MvPolynomial.pderiv i (linearForm a ^ n) = _
  rw [Derivation.leibniz_pow]
  rw [show MvPolynomial.pderiv i (linearForm a) =
      MvPolynomial.C (a i) from partial_linearForm i a]
  simp [nsmul_eq_mul]
  ring

end

end TernarySeptic
