import TernarySeptic.Basic

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic
noncomputable section

abbrev Forms (k : ℕ) := ↥(MvPolynomial.homogeneousSubmodule (Fin 3) ℂ k)

private def degreeEquiv (k : ℕ) :
    {d : Fin 3 →₀ ℕ // d.degree = k} ≃ Sym (Fin 3) k where
  toFun d := ⟨d.val.toMultiset, (Finsupp.card_toMultiset _).trans d.property⟩
  invFun s := ⟨s.val.toFinsupp, (Multiset.toFinsupp_sum_eq _).trans s.property⟩
  left_inv _ := Subtype.ext (Finsupp.toMultiset_toFinsupp _)
  right_inv _ := Subtype.ext (Multiset.toFinsupp_toMultiset _)

def formsBasis (k : ℕ) : Module.Basis (Sym (Fin 3) k) ℂ (Forms k) := by
  unfold Forms
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  exact (MvPolynomial.basisRestrictSupport ℂ {d : Fin 3 →₀ ℕ | d.degree = k}).reindex
    (degreeEquiv k)

instance formsFinite (k : ℕ) : FiniteDimensional ℂ (Forms k) :=
  Module.Finite.of_basis (formsBasis k)

theorem finrank_forms (k : ℕ) : Module.finrank ℂ (Forms k) = (k+2).choose 2 := by
  classical
  rw [Module.finrank_eq_card_basis (formsBasis k), Sym.card_sym_eq_choose, Fintype.card_fin,
    show 3 + k - 1 = k + 2 by omega, Nat.choose_symm_add]

theorem linearForm_homogeneous (p : Fin 3 → ℂ) : (linearForm p).IsHomogeneous 1 := by
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
    (MvPolynomial.isHomogeneous_X ℂ i).C_mul (p i)

end
end TernarySeptic
