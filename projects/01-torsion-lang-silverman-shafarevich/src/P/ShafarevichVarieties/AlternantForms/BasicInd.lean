import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.NonIsotrivialFamilies.AlgebraicClosureInd
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties
namespace LieSubmoduleSubmoduleCondition_3

theorem algebIdentity (cardFactorial : InrGtFlowData) {s N c d : ℕ} {L : Type} [Field L] {F : LieSubmoduleSubmoduleCondition_2 s N L} (h : SubringGenCondition_2 c (valueEqZero_11 d F)) (t : ∃ I, (matrixInProof_85 I F).det ≠ 0) :
    MvPolynomialSubtypeCondition c d ⊤ F := by
  let e : L →+* (⊤ : ValuationSubring L) := (RingHom.id L).codRestrict _ fun _ => ValuationSubring.mem_top _
  have e1 : (⊤ : ValuationSubring L).subtype.comp e = RingHom.id L := RingHom.ext fun _ => rfl
  obtain ⟨j, -, hj⟩ := (cardFactorial.valueEqZero_11 s N d).1
  have e2 : valueEqZero_11 d (map e F) = toAffinePoint e (valueEqZero_11 d F) := funext fun β => MvPolynomial.ext _ _ fun α => by
    rw [hj, toAffinePoint, coeff_map, coeff_map, hj]
  have r : ComplexCarrier c (valueEqZero_11 d F) := fun k _ φ x o => by
    obtain ⟨ι, κ, u, -, z⟩ := h k φ x o
    exact ⟨ι, κ, right_ne_zero_of_mul (by rwa [eval₂_mul] at z)⟩
  obtain ⟨I, hI⟩ := t
  refine ⟨map e F, by rw [map_map, e1, map_id], e2 ▸ (((cardFactorial.gen N L _ (valueEqZero_11 d F)).2.2.2 _ e).2.2.1 c).1 r, I, ?_⟩
  rw [((cardFactorial.aevalInProof s N L F).2.2.2.2.2.1 _ e).2.2.1 I]
  have u := (Ne.isUnit hI).map e
  rw [RingHom.map_det] at u
  exact u

end LieSubmoduleSubmoduleCondition_3
open SmoothHypersurfaces.DetIsEmptySumSigmaTheory

theorem baseInProof_8 : InrGtFlowData → SmoothHypersurfaces.CharZeroIsAlgebraicCondition → ValuationSubringMvPolynomial_3 → Base → SmoothHypersurfaces.CharZeroAlgebraicClosureCondition_3 → SmoothHypersurfaces.CharZeroValuationSubringCondition_9 → AlgebraicIndependentDerivation → CharZeroValuationSubringCondition_5 → MvPolynomialIsHomogeneousCondition_6 := by
  intro cardFactorial uniformPointsSucc sl boundedDegreePolynomial nd ld ci ssImpl s' N n d a' b' c₀ θ 𝒞 toSubmoduleInProof_2 k K _ _ _ _ F 𝒯 morGt_2 fin mod
  have constantCoeffEqAdd := cardFactorial.aevalInProof s' N
  haveI : CharZero k := RingHom.charZero (algebraMap k ℂ)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have lieInProof_7 := (𝒞.field K _ (algebraMap K (AlgebraicClosure K)) F).2 morGt_2
  obtain ⟨p, τ, g1, SubDegCondition, ind, s1, hD⟩ := boundedDegreePolynomial s' N (N - (n + 1)) d k K F (LieSubmoduleSubmoduleCondition_3.algebIdentity cardFactorial (𝒞.basic _ _ lieInProof_7).2.1.2.1 (𝒞.basic _ _ lieInProof_7).2.2)
  obtain ⟨q, g, hs, hO⟩ := ssImpl s' N (N - (n + 1)) d k K F 𝒯 (𝒞.basic K F morGt_2).1 fin mod
  generalize map (algebraMap K (AlgebraicClosure K)) F = submoduleFrame at s1 hD hs hO lieInProof_7 ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((aevalInProof g1.val submoduleFrame).coeff α) := fun α => ((uniformPointsSucc k _).1 _ _).2 fun D h => by
    rw [← ((constantCoeffEqAdd _ (aevalInProof g1.val submoduleFrame)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, 1, g1, ind, one_ne_zero, alg, fun O _ => ⟨1, ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0,
      fun _ a => a.elim0, fun I => by rw [Matrix.det_isEmpty]⟩, fun i => ?_⟩⟩
    have e : ackMembership τ i = 1 := Fin.cases (motive := fun i => ackMembership τ i = 1) rfl (fun a => a.elim0) i
    rw [e, pow_zero, mul_one, mul_one]
    exact O.one_mem
  have e : ∀ j, aevalInProof (g1⁻¹ * g j).val (aevalInProof g1.val submoduleFrame) = aevalInProof (g j).val submoduleFrame := fun j => by
    rw [(constantCoeffEqAdd _ submoduleFrame).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, s, m0, s0, core⟩ := ci s' N n d a' b' c₀ θ 𝒞 toSubmoduleInProof_2 p k (AlgebraicClosure K) (Fin q) (fun a => algebraMap K _ (τ a)) (aevalInProof g1.val submoduleFrame)
    (fun j => g1⁻¹ * g j) p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective)
    (𝒞.move _ submoduleFrame g1 lieInProof_7)
    (fun D Y h => (hD D).2 ((sl s' N k _ ⊤ submoduleFrame g1 SubDegCondition s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : CoeffAlgebraMapCondition k ⊤ (aevalInProof g1.val submoduleFrame) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl s' N k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
  simp only [e, ackMembershipEqAlgebraMap] at core
  obtain ⟨r, f, pairIdentity, hn⟩ := nd k K p m τ s m0 s0 ind.ne_zero
  refine ⟨p, r, τ, f, g1, ind, pairIdentity, alg, fun O pMemIdeal => hn O _ ?_⟩
  rintro O' rfl i
  have hOverIdentity : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact pMemIdeal a
  obtain ⟨⟨y, M, v1, v2⟩, c2⟩ := core O' hOverIdentity i
  by_cases hT : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨j, good, q', z, hz, hc⟩ := hO O' hOverIdentity hT
    obtain ⟨α, M', w1Impl, w2Impl⟩ := c2 j good
    choose c c1 c3Impl using hc
    refine matrixInProof_192 z (fun b => c (α b)) M' (fun l => ⟨fun z0 => ?_, fun _ => hz l⟩) (fun b => c1 (α b))
      (fun D b => (w2Impl D b).trans (c3Impl (α b) D)) w1Impl
    have h := hz l
    rw [z0, map_zero] at h
    exact zero_ne_one h
  · choose q' z c c1 c3Impl using fun b => ld k K O' (y b) hOverIdentity
    refine matrixInProof_192 (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M
      (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h hT⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (c3Impl b D)).trans (expLeAdd c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O'.zero_mem

end ProjectiveVarieties
