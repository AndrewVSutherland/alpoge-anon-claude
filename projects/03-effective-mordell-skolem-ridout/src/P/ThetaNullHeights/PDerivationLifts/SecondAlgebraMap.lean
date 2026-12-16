module
public import P.ThetaNullHeights.PDerivationLifts.CharZeroPrimeCondition
import P.ThetaNullHeights.PDerivationLifts.HringSecond
import P.ThetaNullHeights.PDerivationLifts.ToFunMapOne
import P.ThetaNullHeights.PDerivationLifts.EvalCastRingHom2

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_14
open MvPolynomial PDerivationLifts

public theorem secondAlgebraMap : PrimeCharPCondition_128 := by
  intro p _ σ S _ _ P x ξ
  have ring := toFunMapOne_2 evalCastRingHom_4
  obtain ⟨V, _, first, second, hj, hb⟩ := ring p S 1
  choose v hvImpl using fun j => hb.2 (x (algebraMap (MvPolynomial σ ℤ) P.Ring (X j)), ξ j)
  let h := eval₂Hom (Int.castRingHom V) v
  have e : ∀ a, first (h a) = x.comp (algebraMap _ P.Ring) a := fun a => RingHom.congr_fun (f := first.comp h)
    (MvPolynomial.ringHom_ext (fun r => by simp) fun j => by simpa [h] using congrArg Prod.fst (hvImpl j)) a
  obtain ⟨δ, h₁, h₂⟩ := hringSecond ring p (MvPolynomial σ ℤ) P.Ring S x 1 (fun a => second (h a))
    ⟨fun a b => by rw [map_add, hj.map_add, e, e], fun a b => by rw [map_mul, hj.map_mul, e, e]⟩
  exact ⟨δ, h₁, fun j => by simpa [h, h₂] using congrArg Prod.snd (hvImpl j)⟩

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_14
