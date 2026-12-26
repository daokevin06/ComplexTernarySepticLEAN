import TernarySeptic.Chord
import TernarySeptic.Avoidance
import TernarySeptic.Repeated

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic
open MvPolynomial

def NoCommonQuadric (q R : Polynomial) : Prop :=
  ∀ U : Polynomial, U.totalDegree = 2 → U ∣ q → U ∣ R → False

theorem reduced_pencil_cubic {F q R : Polynomial} (hq : Apolar F 3 q)
    (hn : q ≠ 0) (hR : Apolar F 3 R) (hi : ∀ c : ℂ, R ≠ C c * q)
    (hcop : NoCommonQuadric q R) : ∃ Q, Apolar F 3 Q ∧ Squarefree Q := by
  obtain ⟨i, hw⟩ := exists_wronskian hn hi
  have hs : ∀ D : Polynomial, D * D ∣ q → D * D ∣ R → IsUnit D := by
    intro D hd he
    by_contra hu
    have hd0 : D ≠ 0 := by
      rintro rfl
      simp [hn] at hd
    have hpos := nonunit_degree hd0 hu
    have hdeg := square_degree hn hd
    rw [hq.1.totalDegree hn] at hdeg
    exact hcop (D*D) (by rw [totalDegree_mul_of_isDomain hd0 hd0]; omega) hd he
  obtain ⟨t, ht⟩ := (pencil_squarefree hw hs).exists_notMem
  refine ⟨q + C t * R, ⟨hq.1.add (hR.1.C_mul t), ?_⟩, Classical.byContradiction ht⟩
  intro D hD
  rw [add_mul, mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_add, map_smul,
    hq.2 D hD, hR.2 D hD, smul_zero, add_zero]

/-- A quintic base point would produce two independent cubic equations
with a common quadratic factor. The first passes through p. The second
can be arranged to pass through a point off q. -/
theorem quintics_free_of_pencil {G q R : Polynomial} {p : Fin 3 → ℂ}
    (hn : q ≠ 0) (hp : eval p q = 0) (hv : eval p R ≠ 0)
    (hcop : NoCommonQuadric q R)
    (hspan : ∀ D, Apolar G 3 D → ∃ a b : ℂ, D = C a * q + C b * R)
    (y : Fin 3 → ℂ) (hy : y ≠ 0) : ¬IsBasePoint (pairing G) 2 5 y := by
  intro hb
  obtain ⟨U, hu⟩ : ∃ U, Lifts G 2 U y := (lift_iff (pairing G) 2 5 y).mpr hb
  have hu0 := lift_nonzero hy hu
  have mul (z : Fin 3 → ℂ) :
      ∃ D : Polynomial, D ≠ 0 ∧ U ∣ D ∧ eval z D = 0 ∧ Apolar G 3 D := by
    obtain ⟨L, hl, hl0, hly, hlz⟩ := nonzero_line_through y z
    refine ⟨U * L, mul_ne_zero hu0 hl0, dvd_mul_right _ _, ?_,
      apolar_of_lift_times_line (by decide) hu hl hly⟩
    rw [map_mul, hlz, mul_zero]
  have hdq : U ∣ q := by
    obtain ⟨D, hd, huD, hz, ha⟩ := mul p
    obtain ⟨a, b, rfl⟩ := hspan D ha
    rw [map_add, map_mul, map_mul, hp, mul_zero, zero_add, eval_C] at hz
    have he := (mul_eq_zero.mp hz).resolve_right hv
    rw [he, map_zero, zero_mul, add_zero] at huD hd
    have hna : a ≠ 0 := by
      rintro rfl
      simp at hd
    have he' := dvd_mul_of_dvd_right huD (C a⁻¹)
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hna, map_one, one_mul] at he'
  have hx : ∃ z : Fin 3 → ℂ, eval z q ≠ 0 := by
    by_contra! e
    exact hn (MvPolynomial.funext_iff.mpr (fun z => (e z).trans (map_zero _).symm))
  obtain ⟨z, hz⟩ := hx
  obtain ⟨D, hd, huD, he, ha⟩ := mul z
  obtain ⟨a,b,rfl⟩ := hspan D ha
  have hbn : b ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, add_zero] at hd he
    rw [map_mul, eval_C] at he
    have h := (mul_eq_zero.mp he).resolve_right hz
    rw [h, map_zero, zero_mul] at hd
    exact hd rfl
  have ht : U ∣ C b * R := by
    simpa only [add_sub_cancel_left] using dvd_sub huD (dvd_mul_of_dvd_right hdq (C a))
  have he' := dvd_mul_of_dvd_right ht (C b⁻¹)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hbn, map_one, one_mul] at he'
  exact hcop U (hu.1.totalDegree hu0) hdq he'

theorem cubic_pencil_of_chord {F Q R P : Polynomial} {p q : Fin 3 → ℂ} {u v : ℂ}
    (hP : Apolar F 4 P) (hy : eval p P ≠ 0) (hu : u ≠ 0)
    (he : u * eval p P = v * eval q P)
    (hQ : Apolar F 3 Q) (hQn : Q ≠ 0)
    (hgen : ∀ D, Apolar F 3 D → ∃ c : ℂ, D = C c * Q)
    (hvan : eval p Q = 0 ∧ eval q Q = 0)
    (hR : R.IsHomogeneous 3) (hp : eval p R ≠ 0) (hq : eval q R ≠ 0)
    (hlift : ∀ D : Polynomial, D.IsHomogeneous 4 →
      pairing F (R * D) = u * eval p D - v * eval q D)
    (hcop : NoCommonQuadric Q R) :
    (∃ A, Apolar (chordResidual F R p q u v) 3 A ∧ Squarefree A) ∧
    ∀ y : Fin 3 → ℂ, y ≠ 0 →
      ¬IsBasePoint (pairing (chordResidual F R p q u v)) 2 5 y := by
  have hz (D : Polynomial) (hD : Apolar F 3 D) : eval p D = 0 ∧ eval q D = 0 := by
    obtain ⟨c, rfl⟩ := hgen D hD
    rw [map_mul, map_mul, hvan.1, hvan.2, mul_zero, mul_zero]
    exact ⟨rfl, rfl⟩
  have hk := chord_kernel hP hy hu he hz hR hp hq hlift
  constructor
  · have hQ' := (hk Q).mpr ⟨0, by simpa using hQ⟩
    have hr' : Apolar (chordResidual F R p q u v) 3 R := two_power_cubic hR hp hq hlift
    apply reduced_pencil_cubic hQ' hQn hr' _ hcop
    intro c hc
    exact hp (by rw [hc, map_mul, hvan.1, mul_zero])
  · apply quintics_free_of_pencil hQn hvan.1 hp hcop
    intro D hD
    obtain ⟨b, hb⟩ := (hk D).mp hD
    obtain ⟨a, ha⟩ := hgen _ hb
    exact ⟨a, b, sub_eq_iff_eq_add.mp ha⟩

end TernarySeptic
