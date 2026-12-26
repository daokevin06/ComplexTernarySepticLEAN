import TernarySeptic.QuadraticAvoidance
import TernarySeptic.Sections

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

noncomputable section
namespace TernarySeptic
open MvPolynomial

/-- A width-one component of a unique apolar cubic gives a reduced
cubic--quintic intersection after changing two powers. -/
theorem rankLE_nine_chord {F Q L P D : Polynomial} (hF : Septic F)
    (hQ : Apolar F 3 Q) (hqn : Q ≠ 0)
    (hgen : ∀ A, Apolar F 3 A → ∃ c : ℂ, A = C c * Q)
    (hL : L.IsHomogeneous 1) (hp : Prime L) (hlq : L ∣ Q)
    (hP : Apolar F 4 P) (hn : ¬L ∣ P)
    (hres : ∀ A, Apolar F 4 A → ∃ c : ℂ, L ∣ A - C c * P)
    (hd : D.IsHomogeneous 3) (hj : Apolar F 4 (D * L)) (hdn : ¬L ∣ D) :
    RankLE F 17 := by
  classical
  have hv : ∀ A, Apolar F 3 A → L ∣ A := by
    intro A hA
    obtain ⟨c, rfl⟩ := hgen A hA
    exact dvd_mul_of_dvd_right hlq _
  obtain ⟨ι, inst, A, ha, hi, havoid⟩ :=
    Secant.avoid_quadratic_divisors (F := F) hqn hL hp.ne_zero hP.1 (fun e => hn (e.symm ▸ dvd_zero L))
  obtain ⟨x, y, R, hx, hy, hxp, hyp, hr, hxr, hyr, hlift, ht⟩ :=
    Secant.choose_chord hL hp hP hn hres hv hd hj hdn A hi
  have hcop := havoid R hr (fun e => hxr (by rw [e, map_zero])) (fun i => by
    rw [hlift _ (ha i)]
    exact ht i)
  have hz : eval x Q = 0 ∧ eval y Q = 0 := by
    obtain ⟨T, ht'⟩ := hlq
    rw [ht', map_mul, map_mul, hx, hy, zero_mul, zero_mul]
    exact ⟨rfl, rfl⟩
  obtain ⟨⟨B, hB, hs⟩, hfree⟩ :=
    cubic_pencil_of_chord (q := y) (v := eval x P) hP hxp hyp
      (mul_comm _ _) hQ hqn hgen hz hr hxr hyr hlift hcop
  have hb := base_free_bound (k := 2) (by decide)
    (chord_septic hF R x y (eval y P) (eval x P)) hB hs hfree (section_choice 3 5 (by decide))
  unfold chordResidual at hb
  exact rankLE_restore (rankLE_restore hb)

end TernarySeptic
end
