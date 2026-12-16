module
public import P.EffectiveVojtaInequality.ModelProximityRelations.Tower

@[expose] public section

noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittVectorMethod.Core (ModelInProof)

namespace EvalNotFalseTheory
variable {γ Φ B : Type} {s : ℕ}

abbrev inlInProof_48 : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ Bool) := Sum.map id Sum.inl

def mvPolynomialInProof_162 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (inlInProof_48 (γ := γ) (s := s))).toRingHom

def mvPolynomialInProof_398 (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ := MvPolynomial.X (Sum.inr (Sum.inr j))

def valuationEqSubring (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  mvPolynomialInProof_162 dl ^ a * (mvPolynomialInProof_398 false * mvPolynomialInProof_398 true) ^ (b + 1)

def polynomialMvPolynomial_4 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  Polynomial.C (mvPolynomialInProof_162 dl ^ (a - k) * mvPolynomialInProof_398 (!j) ^ (b + 1) * mvPolynomialInProof_398 j ^ ((b : ℤ) + 1 + z).toNat) * P

def polynomialMvPolynomial_41 (𝓜 : ModelInProof γ s Φ B) (g : Φ) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) := (𝓜.el g).map mvPolynomialInProof_162

def towerConstantsPolynomial (𝓜 : ModelInProof γ s Φ B) (a b : ℕ) (κ : FrameTopSideSideData Φ B s) :
    TowerConstantsImpl Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => polynomialMvPolynomial_4 𝓜.dl a b 1 κ.side 0 (polynomialMvPolynomial_41 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => polynomialMvPolynomial_4 𝓜.dl a b 2 κ.side 0 (polynomialMvPolynomial_41 𝓜 g * polynomialMvPolynomial_41 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => polynomialMvPolynomial_4 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => polynomialMvPolynomial_4 𝓜.dl a b 1 κ.side (-κ.e i) (polynomialMvPolynomial_41 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) => polynomialMvPolynomial_4 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (polynomialMvPolynomial_41 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def polynomialMvPolynomial_45 (𝓜 : ModelInProof γ s Φ B) (l D a b : ℕ) (κ : FrameTopSideSideData Φ B s) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  polynomialMvPolynomial_4 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (polynomialMvPolynomial_41 𝓜 (𝓜.primrecGtUnpair_2 κ.frame) ^ l * polynomialMvPolynomial_41 𝓜 κ.top ^ D)

def succMaxLe {φ : Type} [Fintype φ] (κ : φ → FrameTopSideSideData Φ B s) : ℕ := ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def valuationIdentity_6 (𝓜 : ModelInProof γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → FrameTopSideSideData Φ B s) (l D : ℕ) :
    UniformlyEncardCondition γ (Fin s ⊕ Bool) (TowerConstantsImpl Φ s) φ where
  D := valuationEqSubring 𝓜.dl (l + D + 2) (succMaxLe κ)
  W := 𝓜.W.map mvPolynomialInProof_162
  z f := towerConstantsPolynomial 𝓜 (l + D + 2) (succMaxLe κ) (κ f)
  β f := polynomialMvPolynomial_45 𝓜 l D (l + D + 2) (succMaxLe κ) (κ f)
  monic := 𝓜.monic.1.map _

theorem natAbsBound_6 {φ : Type} [Fintype φ] (κ : φ → FrameTopSideSideData Φ B s) (f : φ) (i : Fin s) :
    ((κ f).e i).natAbs ≤ succMaxLe κ :=
  calc ((κ f).e i).natAbs ≤ ∑ i, ((κ f).e i).natAbs :=
        Finset.single_le_sum (f := fun i => ((κ f).e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ ∑ i, ((κ f).e i).natAbs + (κ f).N := Nat.le_add_right _ _
    _ ≤ succMaxLe κ := Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem leAddLeftSingleLeSumLe {φ : Type} [Fintype φ] (κ : φ → FrameTopSideSideData Φ B s) (f : φ) : (κ f).N ≤ succMaxLe κ :=
  (Nat.le_add_left _ _).trans (Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f))

section Eval
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

theorem derivationIdentity_109 (q : MvPolynomial (γ ⊕ Fin s) ℤ) : derivationInProof_2 c x (mvPolynomialInProof_162 q) = derivationInProof_2 c (x ∘ Sum.inl) q := by
  simp [derivationInProof_2, mvPolynomialInProof_162, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

theorem derivationEqInr_2 (j : Bool) : derivationInProof_2 c x (mvPolynomialInProof_398 j) = x (.inr j) := by
  simp [derivationInProof_2, mvPolynomialInProof_398]

theorem derivationIdentity_27 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    derivationInProof_2 c x (valuationEqSubring dl a b) = derivationInProof_2 c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [valuationEqSubring, derivationIdentity_109, derivationEqInr_2]

theorem mulIdentity_228 (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    evalDerivation c x Θ (P * P') = evalDerivation c x Θ P * evalDerivation c x Θ P' := by
  simp [evalDerivation]

theorem powIdentity_116 (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (n : ℕ) :
    evalDerivation c x Θ (P ^ n) = evalDerivation c x Θ P ^ n := by
  rw [evalDerivation, evalDerivation, Polynomial.eval₂_pow]

theorem mvPolynomialEqInl (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalDerivation c x Θ (P.map mvPolynomialInProof_162) = evalDerivation c (x ∘ Sum.inl) Θ P := by
  rw [evalDerivation, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext (derivationIdentity_109 c x)

variable {c x Θ}

theorem derivationIdentity_18 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ}
    (j : Bool) {z : ℤ} (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : evalDerivation c x Θ P = derivationInProof_2 c (x ∘ Sum.inl) dl ^ k * w) :
    evalDerivation c x Θ (polynomialMvPolynomial_4 dl a b k j z P) = derivationInProof_2 c x (valuationEqSubring dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hm : ((((b : ℤ) + 1 + z).toNat : ℕ) : ℤ) = z + ((b + 1 : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add, hm]
  rw [polynomialMvPolynomial_4, mulIdentity_228, hP, evalDerivation, Polynomial.eval₂_C, derivationIdentity_27]
  simp only [map_mul, map_pow, derivationIdentity_109, derivationEqInr_2, hx, Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : ModelInProof γ s Φ B) {v : Φ → S}
  (hvImpl : ∀ f, derivationInProof_2 c (x ∘ Sum.inl) 𝓜.dl * v f = evalDerivation c (x ∘ Sum.inl) Θ (𝓜.el f))
include hvImpl

theorem derivationIdentity_122 (g : Φ) : evalDerivation c x Θ (polynomialMvPolynomial_41 𝓜 g) = derivationInProof_2 c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [polynomialMvPolynomial_41, mvPolynomialEqInl, hvImpl]

theorem derivationIdentity_17 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ} (κ : FrameTopSideSideData Φ B s)
    (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : TowerConstantsImpl Φ s) :
    evalDerivation c x Θ (towerConstantsPolynomial 𝓜 a b κ i) = derivationInProof_2 c x (valuationEqSubring 𝓜.dl a b) * κ.towerImpl 𝓜 v u i := by
  rcases i with (_ | g) | (_ | i) | i
  · refine (derivationIdentity_18 u hx 𝓜.dl κ.side _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [derivationIdentity_122 𝓜 hvImpl, pow_one])).trans ?_
    simp [FrameTopSideSideData.towerImpl]
  · refine (derivationIdentity_18 u hx 𝓜.dl κ.side _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [mulIdentity_228, derivationIdentity_122 𝓜 hvImpl, derivationIdentity_122 𝓜 hvImpl]; ring)).trans ?_
    simp [FrameTopSideSideData.towerImpl]
  · refine (derivationIdentity_18 u hx 𝓜.dl κ.side _ 1 (by omega) (by omega)
      (by simp [evalDerivation])).trans ?_
    simp [FrameTopSideSideData.towerImpl]
  · have := hb i
    refine (derivationIdentity_18 u hx 𝓜.dl κ.side _ (v (𝓜.fr κ.frame i)) (by omega) (by omega)
      (by rw [derivationIdentity_122 𝓜 hvImpl, pow_one])).trans ?_
    rfl
  · have := hb i
    refine (derivationIdentity_18 u hx 𝓜.dl κ.side _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega) (by omega)
      (by rw [derivationIdentity_122 𝓜 hvImpl, pow_one])).trans ?_
    rfl

theorem derivationIdentity_15 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ} (κ : FrameTopSideSideData Φ B s)
    (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    evalDerivation c x Θ (polynomialMvPolynomial_45 𝓜 l D a b κ) = derivationInProof_2 c x (valuationEqSubring 𝓜.dl a b) * κ.mvPolynomialInProof_4 𝓜 l D v u := by
  refine (derivationIdentity_18 u hx 𝓜.dl κ.side _ (v (𝓜.primrecGtUnpair_2 κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    (by rw [mulIdentity_228, powIdentity_116, powIdentity_116, derivationIdentity_122 𝓜 hvImpl, derivationIdentity_122 𝓜 hvImpl]; ring)).trans ?_
  simp [FrameTopSideSideData.mvPolynomialInProof_4, zpow_neg, inv_pow]

end Eval
end EvalNotFalseTheory

open EvalNotFalseTheory in
theorem valuationIdentityDerivation : ModelTowerConstantsCondition := by
  intro γ Φ B s 𝓜 φ _ κ l D
  refine ⟨valuationIdentity_6 𝓜 κ l D, ?_, ?_, ?_⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : derivationInProof_2 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      show derivationInProof_2 c x (valuationEqSubring _ _ _) = 0
      rw [derivationIdentity_27, h, zero_pow (by omega), zero_mul])
    have hW' : evalDerivation c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← mvPolynomialEqInl]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ (fun f => (derivationInProof_2 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * evalDerivation c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    show evalDerivation c x Θ (Polynomial.derivative (𝓜.W.map mvPolynomialInProof_162)) ≠ 0
    rw [Polynomial.derivative_map, mvPolynomialEqInl]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW hZImpl hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
    have hValuationEqOne : IsUnit (derivationInProof_2 c' x (valuationIdentity_6 𝓜 κ l D).D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have hIsUnitIdentity := hValuationEqOne
    change IsUnit (derivationInProof_2 c' x (valuationEqSubring _ _ _)) at hIsUnitIdentity
    rw [derivationIdentity_27, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega), IsUnit.mul_iff] at hIsUnitIdentity
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := hIsUnitIdentity
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * evalDerivation c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have hvImpl : ∀ f, derivationInProof_2 c' (x ∘ Sum.inl) 𝓜.dl * v f = evalDerivation c' (x ∘ Sum.inl) Θ (𝓜.el f) := fun f => by
      rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : evalDerivation c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← mvPolynomialEqInl]; exact hW
    have hZ' : Z = (κ f).towerImpl 𝓜 v u := funext fun i => hValuationEqOne.mul_left_cancel ((hZImpl i).trans
      (derivationIdentity_17 𝓜 hvImpl u hx (κ f) (by omega) (natAbsBound_6 κ f) i))
    have hβ' : β = (κ f).mvPolynomialInProof_4 𝓜 l D v u := hValuationEqOne.mul_left_cancel (hβ.trans
      (derivationIdentity_15 𝓜 hvImpl u hx (κ f) (by omega) (leAddLeftSingleLeSumLe κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' hvImpl
  · intro F _ c t ϑ v u hdl hW hvImpl x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, derivationInProof_2 c (x ∘ Sum.inl) 𝓜.dl * v f = evalDerivation c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact hvImpl
    have hD : derivationInProof_2 c x (valuationIdentity_6 𝓜 κ l D).D ≠ 0 := by
      show derivationInProof_2 c x (valuationEqSubring _ _ _) ≠ 0
      rw [derivationIdentity_27, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · show evalDerivation c x ϑ (𝓜.W.map mvPolynomialInProof_162) = 0
      rw [mvPolynomialEqInl]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact derivationIdentity_17 𝓜 hv' u hx (κ f) (by omega) (natAbsBound_6 κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact derivationIdentity_15 𝓜 hv' u hx (κ f) (by omega) (leAddLeftSingleLeSumLe κ f)

end Arithmetic.V.FinitePlaceCoreTheory
