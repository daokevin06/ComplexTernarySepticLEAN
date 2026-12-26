import TernarySeptic.Basic

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySeptic

open MvPolynomial

private theorem prod_variables (m : Fin 3 →₀ ℕ) :
    (∏ i, (X i : Polynomial) ^ m i) = monomial m 1 := by
  rw [← prod_X_pow_eq_monomial]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

private theorem multinomial_term (p : Fin 3 → ℂ) (k : Fin 3 → ℕ) :
    (Nat.multinomial Finset.univ k : Polynomial) * ∏ i, (C (p i) * X i) ^ k i =
      monomial (Finsupp.equivFunOnFinite.symm k)
        ((Nat.multinomial Finset.univ k : ℂ) * ∏ i, p i ^ k i) := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
  rw [show (∏ i, (X i : Polynomial) ^ k i) =
    monomial (Finsupp.equivFunOnFinite.symm k) 1 from
    prod_variables (Finsupp.equivFunOnFinite.symm k)]
  rw [← map_natCast (C : ℂ →+* Polynomial), C_mul_monomial, C_mul_monomial, mul_one]

theorem coeff_linearForm_pow (p : Fin 3 → ℂ) {n : ℕ} (m : Fin 3 →₀ ℕ)
    (hm : m.degree = n) :
    coeff m (linearForm p ^ n) =
      (Nat.multinomial Finset.univ m : ℂ) * ∏ i, p i ^ m i := by
  classical
  unfold linearForm
  rw [Finset.sum_pow_eq_sum_piAntidiag, coeff_sum, Finset.sum_eq_single (⇑m)]
  · rw [multinomial_term, Finsupp.equivFunOnFinite_symm_coe, coeff_monomial, if_pos rfl]
  · intro k _ hkm
    have hk : Finsupp.equivFunOnFinite.symm k ≠ m := by
      intro he
      exact hkm (congrArg (fun f : Fin 3 →₀ ℕ => ⇑f) he)
    rw [multinomial_term, coeff_monomial, if_neg hk]
  · intro h
    exact (h (Finset.mem_piAntidiag.mpr
      ⟨(Finsupp.degree_eq_sum m).symm.trans hm, fun i _ => Finset.mem_univ i⟩)).elim

private def dualMonomial (m : Fin 3 →₀ ℕ) : Polynomial →ₗ[ℂ] ℂ :=
  (Nat.multinomial Finset.univ m : ℂ)⁻¹ • lcoeff ℂ m

/-- On degree seven this is the differential pairing divided by 7 factorial. -/
def pairing : Polynomial →ₗ[ℂ] Polynomial →ₗ[ℂ] ℂ :=
  let B : Polynomial →ₗ[ℂ] Polynomial →ₗ[ℂ] ℂ :=
    Finsupp.linearCombination ℂ dualMonomial
  B.flip

theorem pairing_monomial (F : Polynomial) (m : Fin 3 →₀ ℕ) (c : ℂ) :
    pairing F (monomial m c) =
      c * ((Nat.multinomial Finset.univ m : ℂ)⁻¹ * coeff m F) := by
  exact LinearMap.congr_fun (Finsupp.linearCombination_single ℂ (v := dualMonomial) c m) F

private theorem multinomial_ne_zero (m : Fin 3 →₀ ℕ) :
    (Nat.multinomial Finset.univ m : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.multinomial_pos Finset.univ m).ne'

theorem pairing_power (p : Fin 3 → ℂ) {D : Polynomial} (hD : D.IsHomogeneous 7) :
    pairing (linearForm p ^ 7) D = eval p D := by
  rw [eval_eq' p D]
  conv_lhs => rw [D.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : m.degree = 7 := by
    by_contra h
    exact mem_support_iff.mp hm (hD.coeff_eq_zero h)
  rw [pairing_monomial, coeff_linearForm_pow p m hd, ← mul_assoc (Nat.multinomial Finset.univ m : ℂ)⁻¹,
    inv_mul_cancel₀ (multinomial_ne_zero m), one_mul]

theorem eq_of_pairing_eq {F G : Polynomial} (hF : Septic F) (hG : Septic G)
    (h : ∀ D : Polynomial, D.IsHomogeneous 7 → pairing F D = pairing G D) :
    F = G := by
  apply MvPolynomial.ext
  intro m
  by_cases hm : m.degree = 7
  · have e := h (monomial m 1) (isHomogeneous_monomial 1 hm)
    rw [pairing_monomial, pairing_monomial, one_mul, one_mul] at e
    exact mul_left_cancel₀ (inv_ne_zero (multinomial_ne_zero m)) e
  · exact (IsHomogeneous.coeff_eq_zero hF hm).trans
      (IsHomogeneous.coeff_eq_zero hG hm).symm

theorem seventh_power_septic (p : Fin 3 → ℂ) : Septic (linearForm p ^ 7) := by
  have h : (linearForm p).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X (p i) i)
  exact h.pow 7

theorem rankLE_of_apolar {F : Polynomial} {r : ℕ} (hF : Septic F)
    (p : Fin r → Fin 3 → ℂ)
    (h : ∀ D : Polynomial, D.IsHomogeneous 7 →
      (∀ i, eval (p i) D = 0) → pairing F D = 0) : RankLE F r := by
  let S := homogeneousSubmodule (Fin 3) ℂ 7
  let L (i : Fin r) := (pairing (linearForm (p i) ^ 7)).comp S.subtype
  let K := (pairing F).comp S.subtype
  have hspan : K ∈ Submodule.span ℂ (Set.range L) := by
    apply mem_span_of_iInf_ker_le_ker
    intro D hD
    apply LinearMap.mem_ker.mpr
    apply h D.val D.property
    intro i
    rw [← pairing_power (p i) D.property]
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hD i)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hspan
  refine ⟨c, p, eq_of_pairing_eq hF ?_ ?_⟩
  · exact IsHomogeneous.sum _ _ _ (fun i _ =>
      IsHomogeneous.C_mul (seventh_power_septic (p i)) (c i))
  intro D hD
  have he := LinearMap.congr_fun hc (⟨D, hD⟩ : S)
  rw [LinearMap.coeFn_sum, Finset.sum_apply] at he
  simp only [← MvPolynomial.smul_eq_C_mul, map_sum, map_smul, LinearMap.coeFn_sum,
    Finset.sum_apply]
  exact he.symm

end TernarySeptic

end
