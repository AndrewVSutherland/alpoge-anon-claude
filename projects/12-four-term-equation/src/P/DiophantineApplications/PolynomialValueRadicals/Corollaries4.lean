module
public import P.DiophantineApplications.PolynomialValueRadicals.PrimrecGt
public import P.DiophantineApplications.PolynomialValueRadicals.Corollaries12
public import P.DiophantineApplications.PolynomialValueRadicals.Corollaries7
public import P.DiophantineApplications.PolynomialValueRadicals.ExistsDetExistsNatOneDivLt

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

theorem corollariesInProof_85 {A : ℕ → ℕ → ℕ} (hA : ∀ d m : ℕ, RelativeInequalityAt d (1 / ((m : ℝ) + 1)) (A d m)) :
    CastRingHomSeparableCondition_4 (corollariesInProof_48 corollariesInProof_24 corollariesInProof_27 A) :=
  natDegreeLog_2 polynomialConditionCastRingHom hA

theorem computableGt_108 {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => corollariesInProof_48 corollariesInProof_24 corollariesInProof_27 A p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computableGt_87 primrecGt_8.to_comp primrecGt_7.to_comp hA

theorem corollariesInProof_270 {C' : ℕ → ℕ → ℕ} (hC : ∀ d m : ℕ, SharpInequalityAt d (1 / ((m : ℝ) + 1)) (C' d m)) :
    CastRingHomSeparableCondition_11 (corollariesInProof_76 corollariesInProof_24 corollariesInProof_27 C') :=
  natDegreeLog polynomialConditionCastRingHom hC

theorem computableGt_58 {C' : ℕ → ℕ → ℕ} (hC : Computable₂ C') :
    Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      corollariesInProof_76 corollariesInProof_24 corollariesInProof_27 C' p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computableGt_74 primrecGt_8.to_comp primrecGt_7.to_comp hC

theorem corollariesInProof_218 (F : Type) [Field F] [NumberField F] {K : ℕ → ℕ} (hK : RelativeInequalityAtCondition_2 F K) :
    CastRingHomSeparableCondition_9 F (corollariesInProof_167 corollariesInProof_24 corollariesInProof_27 K) :=
  natDegreeDivLeSelf F polynomialConditionCastRingHom hK

theorem computableGt_282 {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => corollariesInProof_167 corollariesInProof_24 corollariesInProof_27 K p.1 p.2.1 p.2.2 :=
  computableGt_83 primrecGt_8.to_comp primrecGt_7.to_comp hK

theorem arithmeticExplicitInequalities_32 {K : ℕ → ℕ} (hK : ∀ m : ℕ, NaturalInequalityAt (1 / ((m : ℝ) + 1)) (K m)) :
    CastRingHomSeparableCondition_3 (corollariesInProof_10 corollariesInProof_24 corollariesInProof_27 K) :=
  logNatDegree polynomialConditionCastRingHom hK

theorem computableGt_208 {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => corollariesInProof_10 corollariesInProof_24 corollariesInProof_27 K p.1 p.2.1 p.2.2 :=
  computableGt_111 primrecGt_8.to_comp primrecGt_7.to_comp hK

theorem addGt_129 {K : ℕ → ℕ} (hK : ∀ m : ℕ, NaturalInequalityAt (1 / ((m : ℝ) + 1)) (K m)) :
    CastRingHomSeparableCondition_6 (fun e H n => corollariesInProof_10 corollariesInProof_24 corollariesInProof_27 K e H n + 1) :=
  addGt_41 (arithmeticExplicitInequalities_32 hK)

theorem corollariesInProof_421 {K : ℕ → ℕ} (hK : ∀ m : ℕ, NaturalInequalityAt (1 / ((m : ℝ) + 1)) (K m)) :
    CastRingHomSeparableCondition_5 (corollariesInProof_10 corollariesInProof_24 corollariesInProof_27 K) :=
  evalEvalIdentity (arithmeticExplicitInequalities_32 hK)

end Corollaries
