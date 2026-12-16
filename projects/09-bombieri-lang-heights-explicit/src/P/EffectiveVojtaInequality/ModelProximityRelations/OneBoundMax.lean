import P.EffectiveVojtaInequality.DegreeOneTransfer.MulDistinct
import P.EffectiveVojtaInequality.DegreeOneTransfer.Arithmetic

namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open Arithmetic.V.DegreeOneTransfer
open Fintype (card)

theorem oneBoundMax : EffectiveFormLiftCondition_2 := by
  intro hP hCD G G' hGG' hSR ζ φ _ _ d A g C hg hExpSymNonneg
  obtain ⟨⟨hmono, hpowImpl⟩, hitImpl⟩ := hGG'
  have hself : ∀ b, b + 2 ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans (hpowImpl b)
  have hidImpl : id ≤ G := fun b => (Nat.le_add_right b 2).trans (hself b)
  have hDerivativeIdentity_2 : g + 2 ≤ G g := hself g
  have h5 : 5 * G g ≤ G (G g) := by
    have h1 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hpowImpl (G g)
    nlinarith
  have hMulBound_25 : (5 * G g) ^ 5 ≤ G' g :=
    calc (5 * G g) ^ 5 ≤ (5 * G g + 2) ^ (5 * G g + 2) :=
          (Nat.pow_le_pow_left (by omega) 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (5 * G g) := hpowImpl _
      _ ≤ G^[3] g := hmono h5
      _ ≤ G^[3] (G^[96] g) := hmono.iterate 3 (Function.id_le_iterate_of_id_le hidImpl 96 g)
      _ = G^[99] g := (Function.iterate_add_apply G 3 96 g).symm
      _ ≤ G' g := hitImpl g
  have torsionPoints : d ≤ g := by omega
  have hMulEqMulNonneg : (g : ℝ) + 2 ≤ G g := by exact_mod_cast hDerivativeIdentity_2
  refine ⟨(5 * G g) ^ 5, hMulBound_25, mulDistinct_2 finrankFinrankPos hP hCD d A _ C (G d) (G g)
    (fun F _ _ hd x m hm => hd ▸ hSR F x m hm) (by linarith) ?_ ?_ ?_ ?_ (by linarith) ?_ ?_⟩
  · have : (d : ℝ) ≤ g := by exact_mod_cast torsionPoints
    linarith
  · have : (card ζ : ℝ) ≤ g := by exact_mod_cast (by omega : card ζ ≤ g)
    linarith
  · have : (card φ : ℝ) ≤ g := by exact_mod_cast (by omega : card φ ≤ g)
    linarith
  · have : (A : ℝ) ≤ g := by exact_mod_cast (by omega : A ≤ g)
    linarith
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hmono torsionPoints
  · push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (G g)) 5]

end Arithmetic.V.EffectiveForm.ModelProximityRelations
