import P.IntegralShimuraModels.FrobeniusCongruences.CastIdentity
import P.IntegralShimuraModels.FrobeniusCongruences.Matrix

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.hRBoundIdentity
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof
open PureShimura.HeckeFrobenius.Q (subringCard_2)
open PureShimura.LT.A (B)
open PureShimura.AdelicGaloisAction (PrimrecConstCondition isAlgebraicIff castInProof HdImpl)
open PureShimura.matrixInProof_3 (ValuationPrimesFinrankCondition idealEqFinrank)
open PureShimura.Top.MulVecNegTopTheory (linearMapEqBot)
variable {Φ : ℕ → ℕ} {S : EvenAevalIdentityValuationData}
theorem integralBoundMembership_4 {n : ℕ} {L : LieLattice n} {s t : Set (MatrixMvPolynomialCondition n ℚ)} {V : CoeffConstantZeroCondition n} (h : ∀ x ∈ s, ∀ y ∈ t, ad L ℚ x *ᵥ y ∈ V) {x y} (a : x ∈ Submodule.span ℚ s)
    (b : y ∈ Submodule.span ℚ t) : ad L ℚ x *ᵥ y ∈ V :=
  (Submodule.span_le (p := V.comap (ad L ℚ x).mulVecLin)).2 (fun y b => Set.mem_of_eq_of_mem (s := V) (mulVecDotProductEq (L := L) x y) (V.neg_mem
    ((Submodule.span_le (p := V.comap (ad L ℚ y).mulVecLin)).2 (fun x c => Set.mem_of_eq_of_mem (s := V) (mulVecDotProductEq (L := L) y x)
      (V.neg_mem (h x c y b))) a))) b
theorem mulEqZero_10 (g : PureShimuraBounds.submoduleCompletion Φ) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) (epImpl : PureShimuraBounds.M.IsAlgebraicSubringCondition_2 Φ) (sub : PureShimuraBounds.M.SubalgebraCastCondition Φ) : PureShimuraBounds.M.SubfieldSubringCondition (PureShimuraBounds.casesZero Φ) := fun D c 𝔱 R factorialBoundIdentity => by
  have ch := g.subMemSubmodule factorialBoundIdentity.1.1
  have nR : D.n ≤ R := factorialBoundIdentity.1.2.1.1
  obtain ⟨W₀, G, w⟩ : ∃ W₀, ValuationCondition c 𝔱 W₀ ∧ ∀ W, ValuationCondition c 𝔱 W → W₀ ≤ W := ⟨sInf {W | ValuationCondition c 𝔱 W}, ⟨fun x u y v => Submodule.mem_sInf.2 fun W k =>
    k.1 x (Submodule.mem_sInf.1 u W k) y (Submodule.mem_sInf.1 v W k), fun a u => Submodule.mem_sInf.2 fun W k => k.2.1 a u,
      fun U h x r u v => Submodule.mem_sInf.2 fun W k => k.2.2 U h x r u v⟩, fun W k => sInf_le k⟩
  let V (b : ℕ) : CoeffConstantZeroCondition D.n := .span ℚ (zeroLocusGt '' {a | a ∈ W₀ ∧ ∀ i, |a i| ≤ b})
  have finsuppAntidiagIffDegree : Monotone V := fun a b l => Submodule.span_mono (Set.image_mono fun x h => ⟨h.1, fun i => (h.2 i).trans (Int.ofNat_le.2 l)⟩)
  have colIdentity : ∀ b : ℕ, R ≤ b → ∀ x y : MatrixMvPolynomialCondition D.n ℤ, (∀ i, |x i| ≤ b) → (∀ i, |y i| ≤ b) → ad D.L ℤ x *ᵥ y ∈ W₀ → ad D.L ℚ (zeroLocusGt x) *ᵥ zeroLocusGt y ∈ V (b ^ 5) :=
    fun b l x y p q m => Submodule.subset_span ⟨_, ⟨m, PureShimuraBounds.M.sqrtBound_10 (c := fun k => (D.L.c k).map Int.cast) (nR.trans l)
      (fun i j k => (factorialBoundIdentity.1.2.1.2 i j k).trans (Int.ofNat_le.2 l)) p q⟩, castSubgroupZModEq x y⟩
  obtain ⟨k, l, st⟩ := PureShimuraBounds.M.adjoinLeSubmodule (fun k => V (Φ (Φ R) ^ 5 ^ k)) fun a b l =>
    finsuppAntidiagIffDegree (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) l))
  have k1Impl := g.pow R (a := 5) (c := k)
  have k2Impl := g.pow (Φ (Φ R)) (a := Φ (Φ R)) (c := 5 ^ k)
  have k3 := Nat.le_self_pow (pow_pos (show 0 < 5 by norm_num) k).ne' (Φ (Φ R))
  simp only [pow_succ 5, pow_mul] at st
  generalize Φ (Φ R) ^ 5 ^ k = b at st k2Impl k3
  obtain ⟨e, subIdentity_4⟩ := GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.ex D
  have q : ∀ x : MatrixMvPolynomialCondition D.n ℚ, e *ᵥ isAdicCompleteIdeal x = 0 ↔ ∀ y ∈ D.X, HdImpl D y x := fun x =>
    ⟨fun h y m => by have := (subIdentity_4.2 (isAdicCompleteIdeal x)).2 y m; rwa [h, sub_zero] at this,
      fun h => GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.val subIdentity_4 (zero_mem _) fun y m => by rw [sub_zero]; exact h y m⟩
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℤ (MatrixMvPolynomialCondition D.n ℤ), ∀ a, a ∈ W ↔ zeroLocusGt a ∈ V b :=
    ⟨((V b).restrictScalars ℤ).comap ((Algebra.linearMap ℤ ℚ).compLeft (Fin D.n)), fun _ => Iff.rfl⟩
  have mvPolynomialInProof_15 := (PureShimuraBounds.K.ForAllDataInProof.intermediateFieldSubalgebraGt_2 (Fin D.n) (Φ R) (Set.range fun i j => (e i j : ℂ)) (ch.1.trans ch.2.1) ((Fintype.card_fin _).trans_le (by omega)) (by
    rintro _ ⟨i, rfl⟩ j; exact (epImpl D R e factorialBoundIdentity.1 subIdentity_4).1 i j.1)).1
  have t : ValuationCondition c 𝔱 W := by
    refine ⟨fun x u y v => ?_, fun a h => ?_, fun U h x r u v => ?_⟩ <;> rw [hW]
    · rw [castSubgroupZModEq]
      refine integralBoundMembership_4 ?_ ((hW x).1 u) ((hW y).1 v)
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact st (colIdentity b (by omega) x y p.2 q.2 (G.1 x p.1 y q.1))
    · refine (AddSubgroup.closure_le (V b).toAddSubgroup).2 ?_ (mvPolynomialInProof_15 (zeroLocusGt a) ((PureShimuraBounds.M.rangeIff_19 e _).2 ((q _).2 h)) fun i => Rat.den_intCast _)
      rintro x ⟨p, r⟩
      obtain ⟨x, rfl⟩ : ∃ y, x = zeroLocusGt y := ⟨fun i => (x i).num, funext fun i => (Rat.coe_int_num_of_den_eq_one (r i).1).symm⟩
      refine finsuppAntidiagIffDegree ((g.iterateAttributeLe (j := 1)).trans k3) (Submodule.subset_span ⟨x, ⟨G.2.1 x ((q _).1 ((PureShimuraBounds.M.rangeIff_19 e _).1 p)), fun i => ?_⟩, rfl⟩)
      exact_mod_cast (show |(x i : ℚ)| ≤ PureShimuraBounds.A 1 (Φ R) from (r i).2)
    obtain ⟨D₁, differentiableAtInProof_34, φ, z, natDegreeEqQ, -, s, -⟩ := sub D c 𝔱 R factorialBoundIdentity U r
    obtain ⟨x, rfl⟩ := (natDegreeEqQ.natDegreeEqQ.2.2 x).1 v
    rw [castSubgroupZModEq]
    refine integralBoundMembership_4 ?_ (factorialBoundIdentity.2.2.2 u) (PureShimuraBounds.M.submoduleMembership_104 φ x)
    rintro _ ⟨m, a, rfl, p⟩ _ ⟨j, rfl⟩
    refine finsuppAntidiagIffDegree ((g.pow (Φ R) (a := Φ R) (c := 5)).trans k3) (colIdentity (Φ R) ch.2.1 a (φ *ᵥ Pi.single j 1) (fun i => (p i).trans (Int.ofNat_le.2 ch.2.1))
      (fun i => ?_) (G.2.2 U a _ r m ((natDegreeEqQ.natDegreeEqQ.2.2 _).2 ⟨_, rfl⟩)))
    rw [mulVec_single_one]
    exact ((PureShimuraBounds.K.ForAllDataInProof.denIsIntegral _ _ (PureShimuraBounds.M.pNeNatDegree_3 (s i j))).2.2.2.2.2.2 _ rfl).2
  obtain ⟨d, d0, genIdentity⟩ := gen sp factorialBoundIdentity.2.1
  let E : Matrix {a : MatrixMvPolynomialCondition D.n ℤ // a ∈ W₀ ∧ ∀ i, |a i| ≤ b} (Fin D.n) ℤ := of fun a => a.1
  obtain ⟨r, l, f, k, z, u⟩ := PureShimuraBounds.expSym_6.adjugateEqPerm (PureShimuraBounds.expSym_6.cardFinCardLeOfInjective (Fintype.card_fin D.n).le E)
  refine ⟨_, (PureShimuraBounds.M.detBound_6 g (R := Φ (Φ (Φ R))) (show 65536 ≤ _ by omega) (by omega) (E := E.submatrix f k) fun i j =>
    ((f i).2.2 _).trans (Int.ofNat_le.2 k2Impl)).trans (by omega), Int.natAbs_pos.2 z, fun W' m i => w W' m ((Submodule.span_le (p := W₀)).2
      (by rintro _ ⟨a, rfl⟩; exact a.2.1) (PureShimuraBounds.M.submoduleMembership_2 E f k (fun y h => funext fun j => ?_) i))⟩
  exact PureShimuraBounds.M.matrixInProof_78 d0 (s := {a | a ∈ W₀ ∧ ∀ i, |a i| ≤ b}) (fun a p => congrFun (u y h) ⟨a, p⟩) ((hW _).1 (genIdentity _ t j))

end PureShimura.HeckeFrobenius.hRBoundIdentity
