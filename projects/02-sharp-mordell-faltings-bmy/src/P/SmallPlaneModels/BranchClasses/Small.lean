module
public import P.SmallPlaneModels.BranchClasses.BranchDenom

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

def ValuationSubringNeZeroUnitGermData.mvPolynomialEqAeval_3 (g : ℕ) (hg : 2 ≤ g) : ValuationSubringNeZeroUnitGermData g := ⟨4 * (8 * g - 8), by simp only [Finset.mem_Icc]; omega⟩

structure PivotSecondPowerLcInvData (s : BasisBranchData) (ψ φ : Type) extends LinesBranchData s φ where
  pivot : Fin (branchInProof s.σ.g (4 * (8 * s.σ.g - 8)))
  first : ψ → s.σ.Γ
  second : ψ → s.σ.Γ
  power : ℕ
  power_pos : 0 < power
  setInProof : φ → Set (arithmeticAbelianHeights_3 (Fin s.β.r))
  root : Fin s.β.r
  powDvdIdeal : ∀ f, RootParFinrankBoundJacData.lamInProof (setInProof f) Finset.univ root
  ne_of_mem : ∀ f, ∀ q ∈ setInProof f, q.2.2.1 ≠ q.2.2.2
  hInrMemLines : ∀ f v, EtaleCoordinatesCondition_12 (setInProof f) v → .inr v ∈ lines f
  raise : φ → Fin s.β.r → Fin s.β.r → ℕ
  lower : φ → Fin s.β.r → Fin s.β.r → ℕ

abbrev PivotSecondPowerLcInvData.twoLePivot {s : BasisBranchData} {ψ φ : Type} (c : PivotSecondPowerLcInvData s ψ φ) : BranchCarrier s.σ.g :=
  ⟨ValuationSubringNeZeroUnitGermData.mvPolynomialEqAeval_3 s.σ.g s.σ.two_le, c.pivot⟩

structure ModelMvPolynomialDualIsHomogeneous (R : Type) [CommRing R] where
  num : R[X][Y]
  den : R[X][Y]
  hSizeLeN_2 : R[X][Y]
  hSizeLeN_3 : R[X][Y]
  n : R[X]
  hSizeLeN_4 : R[X]
  hNBound_2 : ℕ
  a : R[X]
  χ : R[X][Y]
  lcInv : R

namespace ModelMvPolynomialDualIsHomogeneous

variable {R S : Type} [CommRing R] [CommRing S] (P : ModelMvPolynomialDualIsHomogeneous R)

def toFunAdditive (f : R →+* S) : ModelMvPolynomialDualIsHomogeneous S where
  num := P.num.map (mapRingHom f)
  den := P.den.map (mapRingHom f)
  hSizeLeN_2 := P.hSizeLeN_2.map (mapRingHom f)
  hSizeLeN_3 := P.hSizeLeN_3.map (mapRingHom f)
  n := P.n.map f
  hSizeLeN_4 := P.hSizeLeN_4.map f
  hNBound_2 := P.hNBound_2
  a := P.a.map f
  χ := P.χ.map (mapRingHom f)
  lcInv := f P.lcInv

def lcInvCoeff : R[X] := C P.lcInv * P.χ.coeff 0

variable {s : BasisBranchData} (b : CoreBranchComputableGtBranchData s R) (A B : s.σ.Γ) (e : ℕ)

structure LeadingDenominatorCondition : Prop where
  fraction : b.kerEqIdeal A ∣ b.polynomialMvPolynomial_4 A (s.σ.s B 1) * P.den - b.polynomialMvPolynomial_4 A (s.σ.s B 0) * P.num
  nonzero : CoeffCondition_11 P.hNBound_2 P.hSizeLeN_4 P.n
  polar : b.kerEqIdeal A ∣ derivative (b.kerEqIdeal A) ^ s.σ.irredInProof * P.hSizeLeN_2 - C P.n
  wronskian : b.kerEqIdeal A ∣
    arithmeticGt (b.kerEqIdeal A) P.den P.num * P.hSizeLeN_3 - C (P.n * P.lcInvCoeff ^ e)
  lcInvInProof : CoeffNatDegreeCondition s.σ.irredInProof P.χ
  hCoeffLeMul : ∀ j, (P.χ.coeff j).natDegree ≤ (s.σ.irredInProof - j) * s.σ.irredInProof
  eqn : b.kerEqIdeal A ∣ ∑ j ∈ Finset.range (s.σ.irredInProof + 1), C (P.χ.coeff j) *
    (b.polynomialMvPolynomial_4 A (s.σ.s B 0) * s.σ.derivativeInProof_3 b.kerEqIdeal (b.polynomialMvPolynomial_4 A) B) ^ j *
      b.polynomialMvPolynomial_4 A (s.σ.s A 0) ^ (s.σ.irredInProof * (s.σ.irredInProof - j))
  matrixDet_4 : CoeffNatDegreeCondition (s.σ.irredInProof * s.σ.irredInProof) P.lcInvCoeff
  normIdentity_2 : P.lcInvCoeff ^ e ∣ 1 - P.a * P.n

def cardLeN : Set R :=
  insert b.U (rangeCoeff_4 (b.kerEqIdeal A) ∪ rangeCoeff_4 P.num ∪ rangeCoeff_4 P.den ∪ rangeCoeff_4 P.hSizeLeN_2 ∪
    rangeCoeff_4 P.hSizeLeN_3 ∪ biUnionSupport P.n ∪ biUnionSupport P.a ∪ biUnionSupport (P.lcInvCoeff ^ e) ∪
      ⋃ i, rangeCoeff_4 (b.polynomialMvPolynomial_4 A (s.basis i) %ₘ b.kerEqIdeal A))

end ModelMvPolynomialDualIsHomogeneous

structure BaseClassesPairLcInvData (s : BasisBranchData) (ψ φ : Type) (R : Type) [CommRing R] where
  base : CoreBranchComputableGtBranchData s R
  classes : PadicValNatData s φ R
  pair : ψ → ModelMvPolynomialDualIsHomogeneous R
  part : φ → Fin s.β.r → Fin s.β.r → R
  hPartEqSmall : φ → Fin s.β.r → Fin s.β.r → R

namespace BaseClassesPairLcInvData

variable {s : BasisBranchData} {ψ φ R S : Type} [CommRing R] [CommRing S] (t : BaseClassesPairLcInvData s ψ φ R)

def toFunAdditive (f : R →+* S) : BaseClassesPairLcInvData s ψ φ S where
  base := t.base.toFunAdditive f
  classes := t.classes.toFunAdditive f
  pair c := (t.pair c).toFunAdditive f
  part c i j := f (t.part c i j)
  hPartEqSmall c i j := f (t.hPartEqSmall c i j)

variable (c : PivotSecondPowerLcInvData s ψ φ)

def small (f : φ) : R := if c.ε f = 0 then t.base.U else t.base.hSizeLeN

def baseInProof_7 (f : φ) : R := if c.ε f = 0 then t.base.hSizeLeN else t.base.U

structure LeadingDenominatorCondition : Prop where
  base : t.base.LeadingDenominatorCondition
  classes : t.classes.LeadingDenominatorCondition c.toLinesBranchData t.base
  pair : ∀ f, (t.pair f).LeadingDenominatorCondition t.base (c.first f) (c.second f) c.power
  updateInverse : ∀ f, t.classes.scale f (.inl c.twoLePivot) = t.base.q ^ (8 * (8 * s.σ.g - 8) * c.ε f)
  hLe_32 : ∀ f (i : BranchCarrier s.σ.g), 4 * (8 * s.σ.g - 8) < i.1.1 →
    t.classes.scale f (.inl i) = t.base.computableGt_4 ^ (c.A * c.ε f)
  part : ∀ f i j, i ≠ j → (t.base.valueImpl j - t.base.valueImpl i) * t.small c f ^ c.raise f i j =
    t.small c f ^ c.lower f i j * t.part f i j
  hPartEqSmall : ∀ f i j, i ≠ j → t.part f i j * t.hPartEqSmall f i j = t.small c f

def cardLeN : ψ ⊕ φ → Set R
  | .inl f => (t.pair f).cardLeN t.base (c.first f) c.power
  | .inr f => insert (t.small c f) (t.classes.cardLeN c.toLinesBranchData t.base f ∪ t.base.matrixIdentity_3 '' c.setInProof f ∪
      Set.range (fun ijImpl : Fin s.β.r × Fin s.β.r => t.part f ijImpl.1 ijImpl.2) ∪
      Set.range fun ijImpl : Fin s.β.r × Fin s.β.r => t.hPartEqSmall f ijImpl.1 ijImpl.2)

def finInf : ψ ⊕ φ → R
  | .inl _ => t.base.hSizeLeN
  | .inr f => t.baseInProof_7 c f * t.base.computableGt_4 ^ c.ε f

end BaseClassesPairLcInvData

end Arithmetic.CurveReduction
