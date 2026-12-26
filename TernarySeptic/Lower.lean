import TernarySeptic.LowerMatrix
import TernarySeptic.Rank
import TernarySeptic.Pairing

/-!
# The rank lower bound

The two normalized coefficients of the witness are 1/105 and 1/7.
A putative expression by sixteen powers would provide the corresponding
affine moments, contradicting the off-line bound.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic
open MvPolynomial

private def expo (i j : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![7 - (i + j), i, j]

private theorem expo_degree (i j : ℕ) (h : i + j ≤ 7) : (expo i j).degree = 7 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  change 7 - (i + j) + i + j = 7
  omega

private theorem expo_eq (a b i j : ℕ) : expo a b = expo i j ↔ i = a ∧ j = b := by
  constructor
  · intro he
    exact ⟨congrArg (fun m : Fin 3 →₀ ℕ => m 1) he.symm,
      congrArg (fun m : Fin 3 →₀ ℕ => m 2) he.symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem witness_mono :
    witness = monomial (expo 2 4) 1 + monomial (expo 6 1) 1 := by
  simp only [witness, X_pow_eq_monomial]
  simp only [X, monomial_mul, one_mul]
  have h₁ : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 2 +
      Finsupp.single 2 4 = expo 2 4 := by
    ext k
    fin_cases k <;> simp [expo]
  have h₂ : Finsupp.single (1 : Fin 3) 6 + Finsupp.single 2 1 = expo 6 1 := by
    ext k
    fin_cases k <;> simp [expo]
  rw [h₁, h₂]

private theorem witness_coeff (i j : ℕ) :
    coeff (expo i j) witness =
      (Nat.multinomial Finset.univ (expo i j) : ℂ) *
        (if i = 2 ∧ j = 4 then (1 : ℂ) / 105 else
          if i = 6 ∧ j = 1 then (1 : ℂ) / 7 else 0) := by
  simp only [witness_mono, coeff_add, coeff_monomial, expo_eq]
  by_cases h : i = 2 ∧ j = 4
  · obtain ⟨rfl, rfl⟩ := h
    change _ = (Nat.multinomial Finset.univ ![1, 2, 4] : ℂ) * _
    norm_num [Nat.multinomial_univ_three, Nat.factorial]
  by_cases h' : i = 6 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h'
    change _ = (Nat.multinomial Finset.univ ![0, 6, 1] : ℂ) * _
    norm_num [Nat.multinomial_univ_three, Nat.factorial]
  simp [h, h']

theorem witness_not_sixteen : ¬ RankLE witness 16 := by
  rintro ⟨c, p, he⟩
  apply moments_impossible c (fun k => p k 0) (fun k => p k 1) (fun k => p k 2)
  intro i j hij
  have hn : (Nat.multinomial Finset.univ (expo i j) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos Finset.univ (expo i j)).ne'
  apply mul_left_cancel₀ hn
  rw [← witness_coeff, he, coeff_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff_C_mul, coeff_linearForm_pow (p k) (expo i j) (expo_degree i j hij),
    Fin.prod_univ_three]
  change _ = c k * (_ * (p k 0 ^ (7 - (i + j)) * p k 1 ^ i * p k 2 ^ j))
  ring

theorem maximum_lower : ∃ F : Polynomial, Septic F ∧ ¬ RankLE F 16 :=
  ⟨witness, witness_septic, witness_not_sixteen⟩

end TernarySeptic
end
