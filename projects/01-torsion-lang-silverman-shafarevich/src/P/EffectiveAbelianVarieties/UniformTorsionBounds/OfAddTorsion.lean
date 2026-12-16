import P.EffectiveAbelianVarieties.UniformTorsionBounds.ComplexToGrp

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.SubSubmoduleCondition
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open ExplicitAbelianVarieties (AlgebraicNumbersChartOpensComplex ComplexCarrier AllDataCondition)

section
variable {α β κ : Type}

theorem mulIdentity_25 [Fintype β] (n : ℕ+) (x : Matrix α β subringZMod) (y : Matrix β κ subringZMod) : fractionRingAlgebraMap n (x * y) = fractionRingAlgebraMap n x * fractionRingAlgebraMap n y :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp subringZMod.subtype)

theorem zModIdentity_71 (n : ℕ+) (a : Matrix α β ℤ) : fractionRingAlgebraMap n (adjoinEqA subringZMod a) = adjoinEqA (ZMod n) a := by
  ext i j
  exact map_intCast ((Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp subringZMod.subtype) _

theorem xEqY_32 [Fintype β] [DecidableEq β] {x y : Matrix α β subringZMod} (h : ∀ n p, fractionRingAlgebraMap n x *ᵥ p = fractionRingAlgebraMap n y *ᵥ p) : x = y := by
  ext i j n
  exact congrFun (congrFun (Matrix.ext_iff_mulVec.2 (h n)) i) j

theorem zModGt_8 (R : Type) [Ring R] [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) :
    (adjoinEqA R a *ᵥ fun i => (m i : R)) = fun i => ((a *ᵥ m) i : R) := by
  funext i
  simp [mulVec, dotProduct]

theorem mulVecDotProductGt_5 [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((adjoinEqA ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : Ground} {A B : AbelianVariety K} {g g' : ℕ} {e : Algebraic →+* ℂ}

def ad (P : GeometricPoint A) : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A) := Additive.ofMul P

theorem inj : Function.Injective (GaloisIsCommMonObjOfIsProperOfTheory.Pt.map (avImpl A) e rfl : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A) →+ _) :=
  AllData.injectiveInProof_3 (ThetaConstants.repEqZero.comapIffValuation (avImpl A)) e rfl

variable {Φ : frameInProof A g} {Φ' : frameInProof B g'} {F : AlgebraicNumbersChartOpensComplex (avImpl A) e g} {F' : AlgebraicNumbersChartOpensComplex (avImpl B) e g'}
  {φ : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A) →+ GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl B)} {a : Matrix (ComplexCarrier g') (ComplexCarrier g) ℤ}

theorem ofAddIdentity (h : subringInProof_28 F F' φ a)
    (t : ∀ (n : ℕ+) (m : ComplexCarrier g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : ComplexCarrier g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom)
    (n : ℕ+) (p : ComplexCarrier g → ZMod n) :
    φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (adjoinEqA (ZMod n) a *ᵥ p))) := by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, mulVecDotProductGt_5])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (zModGt_8 (ZMod n) a m)).trans (t' n _))).symm)

theorem castGtNeSec (Φ : frameInProof A g) (s : DualCondition K) (n : ℕ+) (p) :
    overSpec s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (fractionRingAlgebraMap n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

end TorsionPoints.P.SubSubmoduleCondition

open TorsionPoints.P.SubSubmoduleCondition Matrix Multiplicative in
theorem TorsionPoints.P.inlEqMvPolynomial (_ : TorsionPoints.EvalDetLogCondition) (lin : TorsionPoints.CardCondition_2) : TorsionPoints.ValuationSubringIdealCondition_5 := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩ s a ha
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
  obtain ⟨a', c, r'⟩ := l₂ _ (AllData.MvPolynomialCondition_2.distribSMulToAddMonoidHom p (overSpec s))
  refine ⟨a', ⟨by rw [j, j']; exact c, fun x hx => ?_⟩, xEqY_32 fun n q => ?_⟩
  · obtain rfl := Subgroup.mem_bot.1 hx
    simp
  · have h1 := ofAddIdentity r' t t' n (fractionRingAlgebraMap n (Φ.L.ρ s) *ᵥ q)
    rw [← castGtNeSec Φ s n q] at h1
    change overSpec s • φ ((overSpec s)⁻¹ • overSpec s • ad (Φ.t n (ofAdd q))) = _ at h1
    rw [inv_smul_smul, ofAddIdentity r t t', castGtNeSec] at h1
    have k := (Φ'.mulEqIsOfFinOrder n).1 h1
    rw [mulIdentity_25, mulIdentity_25, zModIdentity_71, zModIdentity_71, ← mulVec_mulVec, ← mulVec_mulVec]
    exact k
