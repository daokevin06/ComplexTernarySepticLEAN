import TernarySeptic.Lifting
import TernarySeptic.Pencil

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic
open MvPolynomial UniqueFactorizationMonoid

theorem nonunit_degree {D : Polynomial} (hd : D ≠ 0) (hu : ¬IsUnit D) :
    0 < D.totalDegree := by
  by_contra! h
  have hc : D = C (coeff 0 D) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have hn : coeff 0 D ≠ 0 := fun he => hd (hc.trans (by rw [he, map_zero]))
  exact hu (isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_iff_ne_zero.mpr hn, hc⟩)

theorem square_degree {q D : Polynomial} (hn : q ≠ 0) (h : D * D ∣ q) :
    2 * D.totalDegree ≤ q.totalDegree := by
  obtain ⟨v, hv⟩ := h
  have he : D * D * v ≠ 0 := hv ▸ hn
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp he
  have hd := (mul_ne_zero_iff.mp ha).1
  rw [hv, totalDegree_mul_of_isDomain ha hb, totalDegree_mul_of_isDomain hd hd]
  omega

private theorem unique_repeated {q P D : Polynomial} (hn : q ≠ 0)
    (hd : q.totalDegree ≤ 3) (hp : Prime P) (hP : P * P ∣ q)
    (hD : D * D ∣ q) (hu : ¬IsUnit D) : P ∣ D := by
  by_contra h
  have hi : IsRelPrime P D := by
    apply (isRelPrime_iff_no_prime_factors hp.ne_zero).mpr
    intro E hE he hf
    exact h ((hf.irreducible.dvd_symm hp.irreducible hE).trans he)
  have hcop : IsRelPrime (P ^ 2) (D ^ 2) := hi.pow
  rw [sq, sq] at hcop
  have hprod : P * D * (P * D) ∣ q := by
    rw [show P * D * (P * D) = P * P * (D * D) by ring]
    exact hcop.mul_dvd hP hD
  have hd0 : D ≠ 0 := by
    rintro rfl
    simp [hn] at hD
  have he := square_degree hn hprod
  rw [totalDegree_mul_of_isDomain hp.ne_zero hd0] at he
  have hp' := nonunit_degree hp.ne_zero hp.not_unit
  have hd' := nonunit_degree hd0 hu
  omega

/-- A system of nonreduced quadrics or cubics has a fixed repeated factor. -/
theorem fixed_repeated_factor {F q : Polynomial} {a : ℕ} (ha : a ≤ 3)
    (hq : Apolar F a q) (hn : q ≠ 0)
    (hbad : ∀ R : Polynomial, Apolar F a R → ¬Squarefree R) :
    ∃ P : Polynomial, Prime P ∧ P.totalDegree = 1 ∧
      ∀ R : Polynomial, Apolar F a R → P * P ∣ R := by
  obtain ⟨D, hd, hu⟩ : ∃ D : Polynomial, D * D ∣ q ∧ ¬IsUnit D := by
    by_contra! h
    exact hbad q hq h
  have hd0 : D ≠ 0 := by
    rintro rfl
    simp [hn] at hd
  obtain ⟨P, hirr, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hP := (mul_dvd_mul hpd hpd).trans hd
  have hdeg := hq.1.totalDegree hn
  have hle := square_degree hn hP
  have hpos := nonunit_degree hp.ne_zero hp.not_unit
  refine ⟨P, hp, by omega, ?_⟩
  intro R hR
  by_cases hi : ∀ c : ℂ, R ≠ C c * q
  · by_contra h
    obtain ⟨i, he⟩ := exists_wronskian hn hi
    have hcommon : ∀ A : Polynomial, A * A ∣ q → A * A ∣ R → IsUnit A := by
      intro A h₁ h₂
      by_contra hu'
      have e := unique_repeated hn (by omega) hp hP h₁ hu'
      exact h ((mul_dvd_mul e e).trans h₂)
    obtain ⟨t, ht⟩ := (pencil_squarefree he hcommon).exists_notMem
    apply ht
    apply hbad
    refine ⟨hq.1.add (hR.1.C_mul t), ?_⟩
    intro A hA
    rw [add_mul, mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_add,
      map_smul, hq.2 A hA, hR.2 A hA, smul_zero, add_zero]
  push_neg at hi
  obtain ⟨c, rfl⟩ := hi
  exact hP.trans (dvd_mul_left _ _)

end TernarySeptic
end
