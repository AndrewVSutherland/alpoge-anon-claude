module
public import P.BinaryFormInterpolation.RationalMapPullbacks.MulBound
public import P.BinaryFormInterpolation.RationalMapPullbacks.VAddLeGenFam2
import P.Framework.SubmoduleSystems.L2Filtrations.ResidualByPow
import P.Framework.PointHyperplaneModels.SL2Representations.OnePointIdentity

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinLSeries.SubalgebraAbsoluteValueCondition
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.ResidueGeometry RadialMetricAction

section Curves

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}

abbrev subfieldInProof_69 (f : (ZMod p)[X]) : (PrimeFieldClosure p)[X] := f.map (algebraMap (ZMod p) (PrimeFieldClosure p))

def onePointSubfield_5 (f g : (ZMod p)[X]) (s : OnePoint (PrimeFieldClosure p)) : OnePoint (PrimeFieldClosure p) := onePoint_4 (subfieldInProof_69 f) (subfieldInProof_69 g) s

def vAddElimVAdd (f g : (ZMod p)[X]) (s : OnePoint (PrimeFieldClosure p)) : ℕ :=
  vAdd s (maxNatDegree f g) (elimVAdd (onePointSubfield_5 f g s) (subfieldInProof_69 f) (subfieldInProof_69 g))

namespace IterateSuccExtZmodTheory

theorem powIdentity_1002 {K : Type} [Field K] (σ : K ≃+* K) (n : ℕ) :
    ∃ τ : K →+* K, ⇑τ = (⇑σ)^[n] := by
  induction n with
  | zero => exact ⟨RingHom.id K, rfl⟩
  | succ n ih =>
    obtain ⟨τ, hτ⟩ := ih
    exact ⟨σ.toRingHom.comp τ, by rw [Function.iterate_succ', ← hτ]; rfl⟩

theorem subfieldIdentity_37 (τ : PrimeFieldClosure p →+* PrimeFieldClosure p) (f : (ZMod p)[X]) : (subfieldInProof_69 f).map τ = subfieldInProof_69 f := by
  simp only [subfieldInProof_69, Polynomial.map_map]
  congr 1
  exact RingHom.ext_zmod _ _

theorem isCoprimeSubfield {f g : (ZMod p)[X]} (hfg : IsCoprime f g) : IsCoprime (subfieldInProof_69 f) (subfieldInProof_69 g) :=
  hfg.map (Polynomial.mapRingHom (algebraMap (ZMod p) (PrimeFieldClosure p)))

theorem subfieldIdentity_42 (f g : (ZMod p)[X]) : maxNatDegree (subfieldInProof_69 f) (subfieldInProof_69 g) = maxNatDegree f g :=
  NatDegreeCMulLeOnePointTheory.onePointEq _ f g

variable (Λ : Frobenius (PrimeFieldClosure p)) (f g : (ZMod p)[X])

theorem onePointIdentity_55 (n : ℕ) (s : OnePoint (PrimeFieldClosure p)) :
    Λ.down n (onePointSubfield_5 f g s) = onePoint_4 (subfieldInProof_69 f) (subfieldInProof_69 g) (Λ.down n s) := by
  obtain ⟨τ, hτ⟩ := powIdentity_1002 Λ.φ.symm n
  have h := NatDegreeCMulLeOnePointTheory.onePointIdentity_12 τ (subfieldInProof_69 f) (subfieldInProof_69 g) s
  rw [subfieldIdentity_37, subfieldIdentity_37] at h
  show OnePoint.map _ (onePoint_4 (subfieldInProof_69 f) (subfieldInProof_69 g) s) = _
  rw [Frobenius.down, ← hτ, h]

theorem powIdentitySubfieldEq (n : ℕ) (s : OnePoint (PrimeFieldClosure p)) : vAddElimVAdd f g (Λ.down n s) = vAddElimVAdd f g s := by
  obtain ⟨τ, hτ⟩ := powIdentity_1002 Λ.φ.symm n
  have h := NatDegreeCMulLeOnePointTheory.elimVAddIdentity τ (onePointSubfield_5 f g s) (subfieldInProof_69 f) (subfieldInProof_69 g)
  rw [subfieldIdentity_37, subfieldIdentity_37] at h
  have hr := onePointIdentity_55 Λ f g n s
  unfold vAddElimVAdd
  change vAdd (Λ.down n s) (maxNatDegree f g) (elimVAdd (onePoint_4 (subfieldInProof_69 f) (subfieldInProof_69 g) (Λ.down n s)) (subfieldInProof_69 f) (subfieldInProof_69 g)) = _
  rw [← hr]
  rw [Frobenius.down, ← hτ, h, NatDegreeCMulLeOnePointTheory.vAddIdentity_7]

theorem vAddIdentity_46 (t : OnePoint (PrimeFieldClosure p)) :
    vAdd t (maxNatDegree (subfieldInProof_69 f) (subfieldInProof_69 g)) (elimVAdd (onePoint_4 (subfieldInProof_69 f) (subfieldInProof_69 g) t) (subfieldInProof_69 f) (subfieldInProof_69 g)) =
      vAddElimVAdd f g t := by
  rw [subfieldIdentity_42]
  rfl

theorem subfieldIdentity_47 (hfg : IsCoprime f g) (hδ : 1 ≤ maxNatDegree f g) {𝔟 : SaturatedFamily M} (hConstBound : 𝔟.HasFiniteDegree) (n : ℕ)
    (s : OnePoint (PrimeFieldClosure p)) :
    (genFam (subfieldInProof_69 f) (subfieldInProof_69 g) (maxNatDegree (subfieldInProof_69 f) (subfieldInProof_69 g)) 𝔟).at Λ n s = 𝔟.at Λ n (onePointSubfield_5 f g s) := by
  have hLe_2 : 1 ≤ maxNatDegree (subfieldInProof_69 f) (subfieldInProof_69 g) := by rw [subfieldIdentity_42]; exact hδ
  unfold SaturatedFamily.at
  rw [onePointIdentity_33 (isCoprimeSubfield hfg) hLe_2 hConstBound, onePointIdentity_55]

theorem supportMonomialGtSubfield (hfg : IsCoprime f g) (hδ : 1 ≤ maxNatDegree f g) {x : OnePoint (PrimeFieldClosure p) → M.Sub Unit} {n : ℕ}
    {𝔟 : SaturatedFamily M} {ε : ℝ} (h : BinaryForms.CondSuccCondition Λ x n 𝔟 ε) :
    BinaryForms.CondSuccCondition Λ (fun s => x (onePointSubfield_5 f g s)) n (genFam (subfieldInProof_69 f) (subfieldInProof_69 g) (maxNatDegree (subfieldInProof_69 f) (subfieldInProof_69 g)) 𝔟) ε := by
  have hLe_2 : 1 ≤ maxNatDegree (subfieldInProof_69 f) (subfieldInProof_69 g) := by rw [subfieldIdentity_42]; exact hδ
  refine ⟨genFam_2 (isCoprimeSubfield hfg) hLe_2 h.1, fun s => ?_⟩
  rw [subfieldIdentity_47 Λ f g hfg hδ h.1]
  exact h.2 (onePointSubfield_5 f g s)

end IterateSuccExtZmodTheory

variable (f g : (ZMod p)[X])

theorem valuationBoundGt_5 (hfg : IsCoprime f g) (hδ : 1 ≤ maxNatDegree f g) (x : submonoidEnd_2 (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) M) :
    SubmonoidEndOnePointCondition (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) fun s => x.1 (onePointSubfield_5 f g s) := by
  intro ε hε
  obtain ⟨n, 𝔟, h⟩ := x.2 ε hε
  exact ⟨n, _, IterateSuccExtZmodTheory.supportMonomialGtSubfield _ f g hfg hδ h⟩

def submonoidEndValuationBound_2 (hfg : IsCoprime f g) (hδ : 1 ≤ maxNatDegree f g) (x : submonoidEnd_2 (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) M) :
    submonoidEnd_2 (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) M :=
  ⟨_, valuationBoundGt_5 f g hfg hδ x⟩

theorem monotoneInProof_63 (hfg : IsCoprime f g) (hδ : 1 ≤ maxNatDegree f g) :
    Monotone (submonoidEndValuationBound_2 (M := M) f g hfg hδ) :=
  fun _ _ h s => h (onePointSubfield_5 f g s)

theorem submonoidEndOnePointEq_2 (hfg : IsCoprime f g) (hδ : 1 ≤ maxNatDegree f g) (x : submonoidEnd_2 (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) M) :
    val (submonoidEndValuationBound_2 f g hfg hδ x) = val x := by
  rw [← submonoidEnd_2.aevalEqEval_2 OnePoint.infty (submonoidEndValuationBound_2 f g hfg hδ x), ← submonoidEnd_2.aevalEqEval_2 (onePointSubfield_5 f g OnePoint.infty) x]
  rfl

theorem submonoidEnd_20 (hfg : IsCoprime f g) (hδ : 1 ≤ maxNatDegree f g) :
    submonoidEndValuationBound_2 (M := M) f g hfg hδ ⊤ = ⊤ :=
  submonoidEnd_2.ext fun s => (submonoidEnd_2.submonoidEndEqTop (onePointSubfield_5 f g s)).trans (submonoidEnd_2.submonoidEndEqTop s).symm

theorem mulBoundInProof_215 (hfg : IsCoprime f g) (hδ : 1 ≤ maxNatDegree f g) (x : submonoidEnd_2 (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) M) :
    (submonoidEndValuationBound_2 f g hfg hδ x).ringHomEqSupport ≤ (maxNatDegree f g : ℝ≥0∞) * x.ringHomEqSupport := by
  have hLe_2 : 1 ≤ maxNatDegree (subfieldInProof_69 f) (subfieldInProof_69 g) := by rw [IterateSuccExtZmodTheory.subfieldIdentity_42]; exact hδ
  have h := MulIInfOfNeTendstoCofiniteTheory.mulBoundInProof_72 (x := x) (y := submonoidEndValuationBound_2 f g hfg hδ x) (a := 1) (b := maxNatDegree f g) one_ne_zero
    (by omega) (fun ε n 𝔟 hn => ⟨n, _, IterateSuccExtZmodTheory.supportMonomialGtSubfield _ f g hfg hδ hn, by
      have hd := mulBoundInProof_233 (IterateSuccExtZmodTheory.isCoprimeSubfield hfg) hLe_2 hn.1
      rw [show ((maxNatDegree (subfieldInProof_69 f) (subfieldInProof_69 g) : ℕ) : ℝ) = (maxNatDegree f g : ℝ) by rw [IterateSuccExtZmodTheory.subfieldIdentity_42]] at hd
      rw [Nat.cast_one, one_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hd (NNReal.coe_nonneg _)⟩)
  simpa using h

theorem submonoidEndIdentity_29 (hfg : IsCoprime f g) (hδ : 1 ≤ maxNatDegree f g) (n : ℕ) {𝔟 : SaturatedFamily M} (hConstBound : 𝔟.HasFiniteDegree) :
    submonoidEndValuationBound_2 f g hfg hδ (submonoidEnd_2.gen (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) n 𝔟 hConstBound) =
      submonoidEnd_2.gen (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) n (genFam (subfieldInProof_69 f) (subfieldInProof_69 g) (maxNatDegree (subfieldInProof_69 f) (subfieldInProof_69 g)) 𝔟)
        (genFam_2 (IterateSuccExtZmodTheory.isCoprimeSubfield hfg) (by rw [IterateSuccExtZmodTheory.subfieldIdentity_42]; exact hδ) hConstBound) :=
  submonoidEnd_2.ext fun s => (IterateSuccExtZmodTheory.subfieldIdentity_47 _ f g hfg hδ hConstBound n s).symm

theorem submonoidEndLeRflLe (hfg : IsCoprime f g) (hδ : 1 ≤ maxNatDegree f g) (x y : submonoidEnd_2 (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) M) :
    RealValuedLattice.rankDistance (submonoidEndValuationBound_2 f g hfg hδ x) (submonoidEndValuationBound_2 f g hfg hδ y) ≤ RealValuedLattice.rankDistance x y :=
  (submonoidEnd_2.iffSubBoundMonotone _ _ _).2 fun s => (submonoidEnd_2.iffSubBoundMonotone x y _).1 le_rfl (onePointSubfield_5 f g s)

theorem submonoidEndBound_16 (hfg : IsCoprime f g) (hδ : 1 ≤ maxNatDegree f g) (x : submonoidEnd_2 (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) M)
    (s : OnePoint (PrimeFieldClosure p)) (z : M.F) :
    (vAddElimVAdd f g s : ℝ) * submonoidEnd_2.isIntegralToSubring (onePointSubfield_5 f g s) z x ≤ submonoidEnd_2.isIntegralToSubring s ((vAddElimVAdd f g s : ℝ≥0) • z) (submonoidEndValuationBound_2 f g hfg hδ x) := by
  have hLe_2 : 1 ≤ maxNatDegree (subfieldInProof_69 f) (subfieldInProof_69 g) := by rw [IterateSuccExtZmodTheory.subfieldIdentity_42]; exact hδ
  refine MulIInfOfNeTendstoCofiniteTheory.isClosedLeClosureSubsetLe (c := fun x => (vAddElimVAdd f g s : ℝ) * submonoidEnd_2.isIntegralToSubring (onePointSubfield_5 f g s) z x)
    (c' := fun x => submonoidEnd_2.isIntegralToSubring s ((vAddElimVAdd f g s : ℝ≥0) • z) (submonoidEndValuationBound_2 f g hfg hδ x))
    (A := vAddElimVAdd f g s * radius z) (A' := radius ((vAddElimVAdd f g s : ℝ≥0) • z))
    (mul_nonneg (Nat.cast_nonneg _) dist_nonneg) dist_nonneg ?_ ?_ ?_ x
  · intro x y
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (submonoidEnd_2.subLeMatrix _ _ _ _) (Nat.cast_nonneg _)
  · intro x y
    exact (submonoidEnd_2.subLeMatrix _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (submonoidEndLeRflLe f g hfg hδ x y)) dist_nonneg)
  · intro n 𝔟 h
    rw [submonoidEndIdentity_29 f g hfg hδ n h, submonoidEnd_2.genIdentity_4, submonoidEnd_2.genIdentity_4]
    simp only [SaturatedFamily.submonoidEndSupportMonomial]
    have hc := vAddLeGenFam (IterateSuccExtZmodTheory.isCoprimeSubfield hfg) hLe_2 h ((Frobenius.ofPerfectRing (PrimeFieldClosure p) p).down n s)
      ((Frobenius.ofPerfectRing (PrimeFieldClosure p) p).Q n • z)
    rw [IterateSuccExtZmodTheory.vAddIdentity_46, IterateSuccExtZmodTheory.powIdentitySubfieldEq] at hc
    have hs : (vAddElimVAdd f g s : ℝ≥0) • ((Frobenius.ofPerfectRing (PrimeFieldClosure p) p).Q n • z) =
        (Frobenius.ofPerfectRing (PrimeFieldClosure p) p).Q n • ((vAddElimVAdd f g s : ℝ≥0) • z) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [hs] at hc
    rw [IterateSuccExtZmodTheory.onePointIdentity_55, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (NNReal.coe_nonneg _)

def monotoneSubmonoidEnd (hfg : IsCoprime f g) (hδ : 1 ≤ maxNatDegree f g) (ξ : MonotoneCharZeroCondition p M) : MonotoneCharZeroCondition p M :=
  L2Filtration.mapRankPreserving ⟨submonoidEndValuationBound_2 f g hfg hδ, monotoneInProof_63 f g hfg hδ⟩ (submonoidEndOnePointEq_2 f g hfg hδ) (submonoidEnd_20 f g hfg hδ) ξ

end Curves

end ArtinLSeries.SubalgebraAbsoluteValueCondition
