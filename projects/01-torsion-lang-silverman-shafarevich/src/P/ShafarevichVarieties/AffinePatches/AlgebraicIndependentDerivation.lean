import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.NonIsotrivialFamilies.AlgebraicClosureInd
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces Matrix

namespace ProjectiveVarieties
namespace ToRatAlgebraDivisionRingTheory_2
open SmoothHypersurfaces.DetIsEmptySumSigmaTheory

def AlgebraicIndependentDerivation_2 (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := ∀ (s N n d a b p : ℕ) (J : Type) [Finite J]
  (τ : Fin p → L) (F : LieSubmoduleSubmoduleCondition_2 s N L) (h : J → GL (Fin N) L), 0 < a → 0 < b → 0 < p → AlgebraicIndependent k τ →
  ArithmeticActionMvPolynomial n d a b F → (∀ (D : Derivation k L L) Y, supportMonomial_4 D F = instMulActionInProof Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → supportMonomial_4 D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O →
    (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), ackMembership τ i * singleIdentity_2 π (fun t => M' (I t)) ∈ O) ∧
    ∀ j, MvPolynomialSubtypeCondition (N - (n + 1)) d O (aevalInProof (h j).val F) → ∃ (α : Fin p → elimInr s N →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
      M' * Mᵀ = 1 ∧ (∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((aevalInProof (h j).val F).coeff (α b))) ∧
        ∀ i (I : Fin m → Fin p), ackMembership τ i * singleIdentity_2 π (fun t => M' (I t)) ∈ O

theorem divisionRingToRatAlgebra (ci : CharZeroIsAlgClosedCondition_53) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (inst : Algebra ℚ L) :
    @AlgebraicIndependentDerivation_2 ℚ L _ _ inst := by
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  intro s N n d a b p J _
  exact ci s N n d a b p L J

theorem cardEquivFin_6 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k L] [Algebra K L] {p m : ℕ}
    {O : ValuationSubring L} {Z : Set K} {τ : Fin p → K} {π : (Fin m → Fin p) → L} {ι : Type} [Fintype ι] (z : ι → K)
    (c : Fin p → ι → L) (M M' : Matrix (Fin p) (Fin p) L) (h1 : ∀ i, z i ≠ 0 ∧ z i ∈ Z) (h2 : ∀ b i, c b i ∈ O)
    (h3 : ∀ (D : Derivation k L L) (b : Fin p), ∑ a, M b a * D (algebraMap K L (τ a)) =
      ∑ i, c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))) (h4 : M' * Mᵀ = 1)
    (h5 : ∀ i (I : Fin m → Fin p), algebraMap K L (ackMembership τ i) * singleIdentity_2 π (fun t => M' (I t)) ∈ O) : MatrixDerivationCondition_3 k O Z τ π :=
  ⟨Fintype.card ι, fun i => z ((Fintype.equivFin ι).symm i), fun b i => c b ((Fintype.equivFin ι).symm i), M, M',
    fun _ => h1 _, fun b _ => h2 b _, fun D b => (h3 D b).trans ((Fintype.equivFin ι).symm.sum_comp
      fun i => c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))).symm, h4, h5⟩

theorem rangeEqIdeal (o : CramerGeneratesSolutionsGlobalData) (nd : CharZeroAlgebraicClosureCondition_5) (k K : Type) [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (ci : AlgebraicIndependentDerivation_2 k (AlgebraicClosure K)) (s' N n d a' b' : ℕ) (F : LieSubmoduleSubmoduleCondition_2 s' N K) (𝒯 : Set (Set K)) (a0 : 0 < a') (b0Impl : 0 < b')
    (morGt_2 : ArithmeticActionMvPolynomial n d a' b' F) (fin : 𝒯.Finite)
    (mod : ∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → MvPolynomialAlgebraicClosure (N - (n + 1)) d O F) :
    ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (g : GL (Fin N) (AlgebraicClosure K)),
      AlgebraicIndependent k τ ∧ π ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((aevalInProof g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over k O → DerivationAckMembershipCondition k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π := by
  have constantCoeffEqAdd := o.aevalInProof s' N
  have sl := o.globalInProof_6
  have lieInProof_7 := ((o.globalInProof s' N n d a' b' K F).2 _ (algebraMap K (AlgebraicClosure K))).2 morGt_2
  have continuousLinearMapProj_3 := (o.globalInProof s' N n d a' b' _ _).1 lieInProof_7
  obtain ⟨p, τ, g1, SubDegCondition, ind, s1, hD⟩ := o.base s' N (N - (n + 1)) d k K F continuousLinearMapProj_3.2.2
  obtain ⟨q, g, hs, hO⟩ := o.subInProof_61 s' N (N - (n + 1)) d k K F 𝒯 morGt_2.valueEqZero_17 fin mod
  have hModInProof := (continuousLinearMapProj_3.1 g1).1
  clear continuousLinearMapProj_3 lieInProof_7
  generalize map (algebraMap K (AlgebraicClosure K)) F = submoduleFrame at s1 hD hs hO hModInProof ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((aevalInProof g1.val submoduleFrame).coeff α) := fun α => ((o.smoothHypersurfaces k _).1 _ _).2 fun D h => by
    rw [← ((constantCoeffEqAdd _ (aevalInProof g1.val submoduleFrame)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, fun _ => 1, g1, ind, fun z => one_ne_zero (congrFun z Fin.elim0), alg, fun O _ =>
      ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0, fun _ a => a.elim0, fun i I => ?_⟩⟩
    have e : ackMembership τ i = 1 := Fin.cases (motive := fun i => ackMembership τ i = 1) rfl (fun a => a.elim0) i
    rw [e, one_mul]
    unfold singleIdentity_2
    exact sum_mem fun _ _ => mul_mem O.one_mem (prod_mem fun t _ => t.elim0)
  have e : ∀ j, aevalInProof (g1⁻¹ * g j).val (aevalInProof g1.val submoduleFrame) = aevalInProof (g j).val submoduleFrame := fun j => by
    rw [(constantCoeffEqAdd _ submoduleFrame).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, π, hAlgebraMapNeZero_2, core⟩ := ci s' N n d a' b' p (Fin q) (fun a => algebraMap K _ (τ a)) (aevalInProof g1.val submoduleFrame)
    (fun j => g1⁻¹ * g j) a0 b0Impl p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective) hModInProof
    (fun D Y h => (hD D).2 ((sl s' N k _ ⊤ submoduleFrame g1 SubDegCondition s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : CoeffAlgebraMapCondition k ⊤ (aevalInProof g1.val submoduleFrame) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl s' N k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
  simp only [e, ackMembershipEqAlgebraMap] at core
  obtain ⟨r, f, pairIdentity, hn⟩ := nd k K p m τ π hAlgebraMapNeZero_2
  refine ⟨p, r, τ, f, g1, ind, pairIdentity, alg, fun O pMemIdeal => hn O _ ?_⟩
  rintro O' rfl
  have hOverIdentity : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact pMemIdeal a
  obtain ⟨⟨y, M, M', v1, v2, v3⟩, c2⟩ := core O' hOverIdentity
  by_cases hT : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨j, good, q', z, hz, hc⟩ := hO O' hOverIdentity hT
    obtain ⟨α, M₁, M₂, w1Impl, w2Impl, submoduleExpSym⟩ := c2 j good
    choose c c1 c3Impl using hc
    refine cardEquivFin_6 z (fun b => c (α b)) M₁ M₂ (fun l => ⟨fun z0 => ?_, fun _ => hz l⟩) (fun b => c1 (α b))
      (fun D b => (w2Impl D b).trans (c3Impl (α b) D)) w1Impl submoduleExpSym
    have h := hz l
    rw [z0, map_zero] at h
    exact zero_ne_one h
  · choose q' z c c1 c3Impl using fun b => o.smoothHypersurfaces_6 k K O' (y b) hOverIdentity
    refine cardEquivFin_6 (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M M'
      (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h hT⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (c3Impl b D)).trans (expLeAdd c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1 v3
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O'.zero_mem

theorem isAlgebraicIntermediateField_23 {L : Type} [Field L] (i i' : Algebra ℚ L) (S : Set L) (x : L)
    (h : letI := i; IsAlgebraic (IntermediateField.adjoin ℚ S) x) :
    letI := i'; IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact h

end ToRatAlgebraDivisionRingTheory_2

theorem morGtFinMap : CramerGeneratesSolutionsGlobalData → CharZeroIsAlgClosedCondition_53 → CharZeroAlgebraicClosureCondition_5 → CharZeroValuationSubringCondition_4 := by
  intro o ci nd s N n d a b K _ _ F 𝒯 a0 b0Impl morGt_2 fin mod
  obtain ⟨p, m, τ, π, g, h1, h2, h3, h4⟩ := ToRatAlgebraDivisionRingTheory_2.rangeEqIdeal o nd ℚ K (ToRatAlgebraDivisionRingTheory_2.divisionRingToRatAlgebra ci _ _) s N n d a b F 𝒯 a0 b0Impl morGt_2 fin mod
  exact ⟨p, m, τ, π, g, h1, h2, fun α => ToRatAlgebraDivisionRingTheory_2.isAlgebraicIntermediateField_23 _ _ _ _ (h3 α), h4⟩

end ProjectiveVarieties
