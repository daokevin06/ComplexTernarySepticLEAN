import TernarySeptic.FiniteIntersection
import TernarySeptic.Affine
import TernarySeptic.Coprime
import TernarySeptic.Pencil

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic

open MvPolynomial UniqueFactorizationMonoid

theorem coprime_from_samples {q : Polynomial} {S : Set Polynomial} (hqn : q ≠ 0)
    (hS : AffineFamily S) (hs : S.Nonempty)
    (sample : ∀ g : Polynomial, Prime g → g ∣ q →
      ∃ p : Fin 3 → ℂ, eval p g = 0 ∧ ∃ A ∈ S, eval p A ≠ 0) :
    ∃ A ∈ S, IsRelPrime q A := by
  classical
  let s := (factors q).toFinset
  have hmem (g : s) : g.val ∈ factors q := Multiset.mem_toFinset.mp g.property
  choose p hp hx using fun g : s =>
    sample g.val (prime_of_factor _ (hmem g)) (dvd_of_mem_factors (hmem g))
  have havoid : ∀ y ∈ Finset.univ.image p, ∃ A ∈ S, eval y A ≠ 0 := by
    intro y hy
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy
    exact hx g
  obtain ⟨A, hA, ha⟩ := affine_avoid hS hs _ havoid
  refine ⟨A, hA, (isRelPrime_iff_no_prime_factors hqn).mpr ?_⟩
  intro d hdq hdA hd
  obtain ⟨g, hg, he⟩ := exists_mem_factors_of_dvd hqn hd.irreducible hdq
  let i : s := ⟨g, Multiset.mem_toFinset.mpr hg⟩
  obtain ⟨v, hv⟩ : i.val ∣ A := he.dvd'.trans hdA
  apply ha (p i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  rw [hv, map_mul, hp, zero_mul]

/-- In a base-point-free affine family one member simultaneously avoids
all the irreducible components of a fixed hypersurface. -/
theorem affine_coprime {q : Polynomial} {S : Set Polynomial}
    (hqn : q ≠ 0) (hS : AffineFamily S)
    (hfree : ∀ p : Fin 3 → ℂ, p ≠ 0 → ∃ A ∈ S, eval p A ≠ 0) :
    ∃ A ∈ S, IsRelPrime q A := by
  classical
  obtain ⟨A, hA, _⟩ := hfree 1 one_ne_zero
  apply coprime_from_samples hqn hS ⟨A, hA⟩
  intro g hg _
  obtain ⟨p, hp, he⟩ := exists_point_avoiding_rays hg {0}
  have hpn : p ≠ 0 := fun h => he 0 (Finset.mem_singleton_self _) 1 (by rw [one_smul, h])
  exact ⟨p, hp, hfree p hpn⟩

private theorem euler_support (i : Fin 3) (g : Polynomial) :
    (X i * pderiv i g).support ⊆ g.support := by
  intro m hm
  rw [mem_support_iff, Pencil.coeff_euler] at hm
  exact mem_support_iff.mpr (mul_ne_zero_iff.mp hm).2

theorem homogeneous_pderiv {q : Polynomial} {a : ℕ} (ha : 1 ≤ a)
    (hq : q.IsHomogeneous a) (i : Fin 3) : (pderiv i q).IsHomogeneous (a - 1) := by
  have he : homogeneousComponent a (X i * pderiv i q) = X i * pderiv i q := by
    apply MvPolynomial.ext
    intro m
    rw [coeff_homogeneousComponent]
    split
    · rfl
    · next h =>
      rw [Pencil.coeff_euler, hq.coeff_eq_zero h, mul_zero]
  rw [homogeneousComponent_mul_left ha (isHomogeneous_X ℂ i)] at he
  have h := homogeneousComponent_isHomogeneous (a - 1) (pderiv i q)
  rw [mul_left_cancel₀ (X_ne_zero i) he] at h
  exact h

private theorem derivative_avoids_prime {g : Polynomial} (hg : Prime g) :
    ∃ i : Fin 3, ¬ g ∣ pderiv i g := by
  have hi : ∀ c : ℂ, g ≠ C c * 1 := by
    intro c h
    rw [mul_one] at h
    have hn : c ≠ 0 := by
      intro e
      exact hg.ne_zero (h.trans (by rw [e, map_zero]))
    exact hg.not_unit (isUnit_iff_eq_C_of_isReduced.mpr ⟨c, isUnit_iff_ne_zero.mpr hn, h⟩)
  obtain ⟨i, hw⟩ := exists_wronskian one_ne_zero hi
  rw [pderiv_one, mul_zero, sub_zero, one_mul] at hw
  have hd := totalDegree_le_of_support_subset (euler_support i g)
  rw [totalDegree_mul_of_isDomain (X_ne_zero _) hw, totalDegree_X] at hd
  refine ⟨i, ?_⟩
  rintro ⟨B, hB⟩
  have hne : g * B ≠ 0 := hB ▸ hw
  rw [hB, totalDegree_mul_of_isDomain hg.ne_zero (mul_ne_zero_iff.mp hne).2] at hd
  omega

private theorem derivative_avoids_component {q g : Polynomial}
    (hs : Squarefree q) (hg : Prime g) (hd : g ∣ q) :
    ∃ i : Fin 3, ¬ g ∣ pderiv i q := by
  obtain ⟨i, h⟩ := derivative_avoids_prime hg
  obtain ⟨B, hB⟩ := hd
  refine ⟨i, ?_⟩
  intro hdiv
  rw [hB, pderiv_mul] at hdiv
  have he := (dvd_add_left (dvd_mul_right g (pderiv i B))).mp hdiv
  have hb := (hg.dvd_or_dvd he).resolve_left h
  apply hg.not_unit
  apply hs g
  rw [hB]
  exact mul_dvd_mul (dvd_refl g) hb

/-- A squarefree form has only finitely many projective singular points.
We cut it with a form of one degree less avoiding all its components. -/
theorem finite_projective_singular {q : Polynomial} {a : ℕ}
    (ha : 1 ≤ a) (hq : q.IsHomogeneous a) (hs : Squarefree q) :
    ∃ u : Finset (Fin 3 → ℂ), (∀ p ∈ u, p ≠ 0) ∧
      ∀ p : Fin 3 → ℂ, p ≠ 0 → eval p q = 0 → (∀ i : Fin 3, eval p (pderiv i q) = 0) →
        ∃ v ∈ u, ∃ c : ℂ, c ≠ 0 ∧ p = c • v := by
  let S : Set Polynomial := {R | R.IsHomogeneous (a - 1) ∧
    ∀ p : Fin 3 → ℂ, (∀ i : Fin 3, eval p (pderiv i q) = 0) → eval p R = 0}
  have hS : AffineFamily S := by
    intro U hU V hV c
    refine ⟨hU.1.add ((hV.1.sub hU.1).C_mul c), ?_⟩
    intro p hp
    rw [map_add, map_mul, map_sub, hU.2 p hp, hV.2 p hp, sub_self, mul_zero, add_zero]
  have hmem (i : Fin 3) : pderiv i q ∈ S :=
    ⟨homogeneous_pderiv ha hq i, fun _ h => h i⟩
  have htest : ∀ g : Polynomial, Prime g → g ∣ q →
      ∃ p : Fin 3 → ℂ, eval p g = 0 ∧ ∃ A ∈ S, eval p A ≠ 0 := by
    intro g hg hd
    obtain ⟨i, hi⟩ := derivative_avoids_component hs hg hd
    by_contra h
    apply hi
    apply dvd_of_vanishes_on_reduced hg.squarefree
    intro p hp
    by_contra he
    exact h ⟨p, hp, pderiv i q, hmem i, he⟩
  obtain ⟨R, hR, hc⟩ := coprime_from_samples hs.ne_zero hS ⟨_, hmem 0⟩ htest
  have hrn : R ≠ 0 := by
    intro hz
    have hu := hc (dvd_refl q) (show q ∣ R by simp [hz])
    have hd := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [hq.totalDegree hs.ne_zero] at hd
    omega
  obtain ⟨u, hu, hcover⟩ := finite_projective_intersection hq hR.1 hs.ne_zero hrn hc
  exact ⟨u, fun p hp => (hu p hp).1, fun p hp hz hd => hcover p hp hz (hR.2 p hd)⟩

end TernarySeptic
end
