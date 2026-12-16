import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.LocCondition
import P.PureShimuraVarieties.RootsAndWeights.IntermediateFieldGt
import P.PureShimuraVarieties.RootsAndWeights.ValueEqZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.SplitTorusWeights
open Matrix PureShimura.L PureShimura.ChevalleyGroups PureShimura.LT.A Module Submodule
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {L : LieLattice n} {Z Z' Z'' : CoeffConstantZeroCondition n} {W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)}
theorem integralBoundLeW (h : ∀ a ∈ Z, comapIdentity (isAdicCompleteIdeal a) ∈ W) : integralBound Z ≤ W := span_le.2 (by
  rintro _ ⟨a, m, rfl⟩
  exact (congrArg (· ∈ W) (funext fun i => Complex.ofReal_ratCast (a i))).mp (h a m))
theorem comapIdentityIff_4 {a : MatrixMvPolynomialCondition n ℚ} : comapIdentity (isAdicCompleteIdeal a) ∈ integralBound Z ↔ a ∈ Z := comapIdentityIffSubmodule.trans submoduleIff_8
theorem comapIdentityIdentity_49 (a b : MatrixMvPolynomialCondition n ℚ) : comapIdentity (isAdicCompleteIdeal (ad L ℚ a *ᵥ b)) = B L (comapIdentity (isAdicCompleteIdeal a)) (comapIdentity (isAdicCompleteIdeal b)) := by rw [← matrixIdentityMapNegEq_2, comapIdentityIdentity_3]
theorem integralBoundMembership_4 (h : ∀ a ∈ Z, ∀ b ∈ Z', ad L ℚ a *ᵥ b ∈ Z'') : ∀ a ∈ integralBound Z, ∀ b ∈ integralBound Z', B L a b ∈ integralBound Z'' := fun _ m =>
  iffSubmoduleMemIInf_3.1 (integralBoundLeW (W := algebraicIndependentEqZero L (integralBound Z') (integralBound Z'')) (fun a u => iffSubmoduleMemIInf_3.2 fun _ v => integralBoundLeW (W := (integralBound Z'').comap (B L _))
    (fun b w => show B L _ _ ∈ _ from comapIdentityIdentity_49 (L := L) a b ▸ comapIdentityIff_4.2 (h a u b w)) v) m)
theorem finrankIdentity_137 : finrank ℂ (integralBound Z) = finrank ℚ Z := by
  have b := finBasis ℚ Z
  have i : LinearIndependent ℂ fun k => algebraMap ℚ ℂ ∘ (b k).1 :=
    linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' Z.subtype Z.ker_subtype)
  rw [show integralBound Z = span ℂ (Set.range fun k => algebraMap ℚ ℂ ∘ (b k).1) from le_antisymm (span_le.2 ?_)
    (span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, (b k).2, rfl⟩)), finrank_span_eq_card i, Fintype.card_fin]
  rintro _ ⟨a, m, rfl⟩
  exact (b.span_eq.ge.trans ((span_le (p := ((span ℂ (Set.range fun k => algebraMap ℚ ℂ ∘ (b k).1)).restrictScalars ℚ).comap
    ((Algebra.linearMap ℚ ℂ).compLeft _ ∘ₗ Z.subtype))).2 (by rintro _ ⟨k, rfl⟩; exact subset_span ⟨k, rfl⟩))) (mem_top (x := ⟨a, m⟩))
section
variable {H : SingleSubmoduleSpanCoprimeData n l} {s op m ν h} (r : StdProjectionData H s op m ν h)
variable (s op h) in
def evalEqZero_3 : s ⊕ s ⊕ s → MatrixMvPolynomialCondition n ℂ := Sum.elim (h ·) (Sum.elim (evalIdentity ·) (evalIdentity <| op ·))
theorem spanLeW (k : ∀ i, evalEqZero_3 s op h i ∈ W) : span ℂ (Set.range (evalEqZero_3 s op h)) ≤ W := span_le.2 (Set.range_subset_iff.2 k)
theorem xMemW {x y} (e : x = y) (m : y ∈ W) : x ∈ W := e ▸ m
theorem evalIdentityIdentity_42 (σ : valuationSubringArithmeticAction) (a : Fin n) : S σ (evalIdentity a) = evalIdentity a :=
  funext fun i => (Pi.apply_single (fun _ => σ) (fun _ => map_zero σ) _ _ _).trans (by rw [map_one])
theorem coeffGtEqZero_2 {a o} (e : H.wt a ≠ 0) : coeffGt H o (evalIdentity a) = 0 := by
  rw [filterIff_4, derivativeEqCoeff]
  exact Int.cast_eq_zero.2 (by_contra fun z => e (add_eq_right.1 (H.grImpl _ _ _ z).symm))
include r
theorem StdProjectionData.adjoinEqTop : LinearIndependent ℂ (evalEqZero_3 s op h) := by
  have c := fun o : s => r.arithmeticActionIdentity_3 o (r.rtImpl o o.2)
  have d : ∀ o o' : s, op o ≠ o' := fun o o' e => by
    have := e ▸ (c o).j2Impl
    by_cases f : o'.1 = o
    · rw [f, (c o).two] at this; omega
    · rw [r.inlIdentity_2 o'.2 o.2 f] at this; omega
  refine .of_pairwise_dual_eq_zero_one _ (Sum.elim ((2 : ℂ)⁻¹ • coeffGt H ·) (Sum.elim (fun o => .proj o.1) fun o => .proj (op o))) ?_ ?_
  · rintro (o | o | o) (o' | o' | o') e
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (((r.co _).2 _).trans (Int.cast_eq_zero.2 (r.inlIdentity_2 o.2 o'.2 fun f => e (by rw [Subtype.ext f]))))
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (coeffGtEqZero_2 (r.rtImpl _ o'.2))
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (coeffGtEqZero_2 (c o').valueNeZero_32)
    · exact (r.co _).1 _ (r.rtImpl _ o.2)
    · exact Pi.single_eq_of_ne (fun f => e (by rw [Subtype.ext f])) _
    · exact Pi.single_eq_of_ne (d o' o).symm _
    · exact (r.co _).1 _ (c o).valueNeZero_32
    · exact Pi.single_eq_of_ne (d o o') _
    · exact Pi.single_eq_of_ne (fun f => e (by
        rw [Subtype.ext (H.one _ _ (add_right_cancel ((f ▸ (c o).topInProof).trans (c o').topInProof.symm)) (r.rtImpl _ o.2))])) _
  · rintro (o | o | o)
    · exact (congrArg ((2 : ℂ)⁻¹ * ·) ((r.co _).2 _)).trans (by rw [(c o).two]; norm_num)
    all_goals exact Pi.single_eq_same _ _
theorem StdProjectionData.inlEqMvPolynomial {x} (u : x ∈ MatrixConditionCondition H) : ∀ y ∈ span ℂ (Set.range (evalEqZero_3 s op h)), B H.L x y ∈ span ℂ (Set.range (evalEqZero_3 s op h)) :=
  fun _ v => mem_comap.1 (spanLeW (by
    rintro (o | o | o)
    · exact mem_comap.2 (xMemW (valueEqZero_151 r.σ u (r.co _).1) (zero_mem _))
    · exact mem_comap.2 (xMemW (evalIdentityEqCoeffGt u _) (smul_mem _ _ (subset_span ⟨.inr (.inl o), rfl⟩)))
    · exact mem_comap.2 (xMemW (evalIdentityEqCoeffGt u _) (smul_mem _ _ (subset_span ⟨.inr (.inr o), rfl⟩)))) v)
theorem StdProjectionData.intermediateFieldGt : Lie.Sub H.L (span ℂ (Set.range (evalEqZero_3 s op h))) := fun _ u => iffSubmoduleMemIInf_3.1 (spanLeW (by
  have k : ∀ (o : s) (a : Fin n), a = o ∨ a = op o → evalIdentity a ∈ span ℂ (Set.range (evalEqZero_3 s op h)) →
      evalIdentity a ∈ algebraicIndependentEqZero H.L (span ℂ (Set.range (evalEqZero_3 s op h))) (span ℂ (Set.range (evalEqZero_3 s op h))) := fun o a e v =>
    iffSubmoduleMemIInf_3.2 fun _ w => mem_comap.1 (spanLeW (by
      have g := smul_mem _ ((m o : ℂ) / 2) (subset_span (R := ℂ) (s := Set.range (evalEqZero_3 s op h)) ⟨.inl o, rfl⟩)
      have z : ∀ {y}, y = 0 → y ∈ span ℂ (Set.range (evalEqZero_3 s op h)) := fun y => y ▸ zero_mem _
      rintro (o' | o' | o')
      · exact (congrArg (· ∈ _) (evalEqCoeff_2 _ _)).mpr (neg_mem (r.inlEqMvPolynomial (r.co _).1 _ v))
      all_goals
        by_cases f : o.1 = o'
        swap
        · first | exact z (r.k3 o.2 o'.2 f e).2.1 | exact z (r.k3 o.2 o'.2 f e).2.2
        obtain rfl := Subtype.ext f
        rcases e with rfl | rfl <;> first
          | exact z (fderivIdentity_5 _)
          | exact (congrArg (· ∈ _) (r.efImpl o.2)).mpr g
          | exact (congrArg (· ∈ _) ((evalEqCoeff_2 _ _).trans (congrArg (-·) (r.efImpl o.2)))).mpr (neg_mem g)) w)
  rintro (o | o | o)
  exacts [iffSubmoduleMemIInf_3.2 (r.inlEqMvPolynomial (r.co _).1), k o _ (.inl rfl) (subset_span ⟨.inr (.inl o), rfl⟩),
    k o _ (.inr rfl) (subset_span ⟨.inr (.inr o), rfl⟩)]) u)
theorem StdProjectionData.finrankLeMinpoly : finrank ℂ (span ℂ (Set.range (evalEqZero_3 s op h))) = 3 * finrank ℂ ↥(span ℂ (Set.range (evalEqZero_3 s op h)) ⊓ MatrixConditionCondition H) := by
  obtain ⟨π, p1, p0⟩ : ∃ π : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ, (∀ x ∈ MatrixConditionCondition H, π x = x) ∧ ∀ a, H.wt a ≠ 0 → π (evalIdentity a) = 0 :=
    ⟨(diagonal fun i => if H.wt i = 0 then (1 : ℂ) else 0).mulVecLin, fun x u => funext fun i => by
      rw [mulVecLin_apply, mulVec_diagonal]
      split_ifs with e
      exacts [one_mul _, (zero_mul _).trans (u i e).symm], fun a e => by
      rw [mulVecLin_apply, diagonal_mulVec_single, if_neg e, zero_mul, Pi.single_zero]⟩
  rw [show span ℂ (Set.range (evalEqZero_3 s op h)) ⊓ MatrixConditionCondition H = span ℂ (Set.range (evalEqZero_3 s op h ∘ .inl)) from le_antisymm
    (fun x u => (congrArg (· ∈ _) (p1 x (mem_inf.1 u).2)).mp (mem_comap.1 (spanLeW ?_ (mem_inf.1 u).1))) (span_le.2 (by
      rintro _ ⟨o, rfl⟩; exact ⟨subset_span ⟨_, rfl⟩, (r.co _).1⟩)), finrank_span_eq_card r.adjoinEqTop,
    finrank_span_eq_card (r.adjoinEqTop.comp _ Sum.inl_injective), Fintype.card_sum, Fintype.card_sum]
  · omega
  rintro (o | o | o)
  · exact mem_comap.2 (xMemW (p1 _ (r.co _).1) (subset_span ⟨o, rfl⟩))
  · exact mem_comap.2 (xMemW (p0 _ (r.rtImpl _ o.2)) (zero_mem _))
  · exact mem_comap.2 (xMemW (p0 _ (r.arithmeticActionIdentity_3 _ (r.rtImpl _ o.2)).valueNeZero_32) (zero_mem _))
end
theorem isUnitIffIsUnitDetMulVecMulVec (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) : ComapIdentityEvalIdentityCondition := fun D 𝔱 l H P s op m ν h finiteIndexInProof_14 M r w notBallCountable rangeLeStar => by
  have u := (isUnit_iff_isUnit_det _).1 M.un
  have pi : ∀ x, P *ᵥ P⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  have inj : Function.Injective P.mulVecLin := mulVec_injective_iff_isUnit.2 M.un
  have colIdentity : ∀ x y, B D.L (P *ᵥ x) (P *ᵥ y) = P *ᵥ B H.L x y := fun x y => by rw [fderivIdentityEvalEq, fderivIdentityEvalEq, mulVec_mulVec, mulVec_mulVec, M.hm]
  have sg : ∀ (σ : valuationSubringArithmeticAction) a, (P⁻¹ * P.map σ) a finiteIndexInProof_14 ≠ 0 → S σ (P *ᵥ evalIdentity finiteIndexInProof_14) = (P⁻¹ * P.map σ) a finiteIndexInProof_14 • P *ᵥ evalIdentity a := fun σ a e => by
    rw [← mulVec_smul, ← (M.sj σ).scalarColumnImage e ((M.sj σ).valueNeZero_45 e w), ← mulVec_mulVec, pi, mulVecDotProductEq_5, evalIdentityIdentity_42]
  obtain ⟨V, hV⟩ : ∃ V, V = (span ℂ (Set.range (evalEqZero_3 s op h))).map P.mulVecLin := ⟨_, rfl⟩
  have sub : Lie.Sub D.L V := by
    rw [hV]
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, r.intermediateFieldGt x a y b, (colIdentity x y).symm⟩
  have inlEqMvPolynomial : ∀ x ∈ integralBound 𝔱, ∀ y ∈ V, B D.L x y ∈ V := fun x a => by
    rw [hV, ← pi x]
    rintro _ ⟨y, b, rfl⟩
    exact ⟨_, r.inlEqMvPolynomial ((M.aevalIff_3 _).1 ((pi x).symm ▸ a)) y b, (colIdentity _ y).symm⟩
  have v0 : P *ᵥ evalIdentity finiteIndexInProof_14 ≠ 0 := fun z => notBallCountable (by rw [z, map_zero])
  have mem : ∀ σ, S σ (P *ᵥ evalIdentity finiteIndexInProof_14) ∈ V := fun σ => by
    obtain ⟨a, e⟩ : ∃ a, (P⁻¹ * P.map σ) a finiteIndexInProof_14 ≠ 0 := by
      by_contra! z
      refine valueNeZero_22 (σ := σ) v0 ?_
      rw [mulVecDotProductEq_5, evalIdentityIdentity_42, ← pi (_ *ᵥ _), mulVec_mulVec _ P⁻¹, mulVec_single_one, show (P⁻¹ * P.map σ).col finiteIndexInProof_14 = 0 from funext z, mulVec_zero]
    rw [sg σ a e, hV]
    obtain ⟨o, k, rfl | rfl⟩ := (rangeLeStar a).2 ⟨σ, e⟩
    exacts [smul_mem _ _ ⟨_, subset_span ⟨.inr (.inl ⟨_, k⟩), rfl⟩, rfl⟩, smul_mem _ _ ⟨_, subset_span ⟨.inr (.inr ⟨_, k⟩), rfl⟩, rfl⟩]
  have min : ∀ W, Lie.Sub D.L W → (∀ σ, S σ (P *ᵥ evalIdentity finiteIndexInProof_14) ∈ W) → V ≤ W := fun W a b => by
    have k : ∀ o ∈ s, ∀ c, c = o ∨ c = op o → P *ᵥ evalIdentity c ∈ W := fun o i c e =>
      let ⟨σ, f⟩ := (rangeLeStar c).1 ⟨o, i, e⟩; (W.smul_mem_iff f).1 (sg σ c f ▸ b σ)
    rw [hV, map_le_iff_le_comap, span_le]
    rintro _ ⟨o | o | o, rfl⟩
    · refine (W.smul_mem_iff (r.matrixEqZero_4 o.2)).1 ((congrArg (· ∈ W) ?_).mp (a _ (k _ o.2 _ (.inl rfl)) _ (k _ o.2 _ (.inr rfl))))
      exact (colIdentity _ _).trans (by rw [r.efImpl o.2, mulVec_smul]; rfl)
    exacts [k _ o.2 _ (.inl rfl), k _ o.2 _ (.inr rfl)]
  obtain ⟨T, hT⟩ := valuationBound_5 a2 fun σ => min (V.comap (S σ)) (lieSub_7 sub σ) fun ρ => mem (ρ.trans σ)
  have y0Impl : comapIdentity D.y₀ ∈ integralBound 𝔱 := comapIdentityIffSubmodule.2 M.factorialBound.1.2.2
  have le : ∀ Z, D.Sub Z → P *ᵥ evalIdentity finiteIndexInProof_14 ∈ integralBound Z → T ≤ Z := fun Z a b x c =>
    comapIdentityIff_4.1 (min _ (integralBoundMembership_4 a) (fun σ => integralBoundMembership_3 σ _ b) (hT ▸ comapIdentityIff_4.2 c))
  have im : ∀ Z (W : Submodule ℂ _), P *ᵥ evalIdentity finiteIndexInProof_14 ∈ integralBound Z → (∀ x ∈ Z, comapIdentity (ad D.L ℝ D.y₀ *ᵥ isAdicCompleteIdeal x) ∈ W) → P *ᵥ evalIdentity finiteIndexInProof_14 ∈ W := fun Z W a b => by
    have c : B D.L (comapIdentity D.y₀) (P *ᵥ evalIdentity finiteIndexInProof_14) ∈ W := integralBoundLeW (W := W.comap (B D.L _)) (fun x i => show B D.L _ _ ∈ W from comapIdentityIdentity_3 (L := D.L) _ _ ▸ b x i) a
    rw [← pi (comapIdentity D.y₀), colIdentity, evalIdentityEqCoeffGt ((M.aevalIff_3 _).1 ((pi _).symm ▸ y0Impl)), mulVec_smul] at c notBallCountable
    exact (W.smul_mem_iff (left_ne_zero_of_smul notBallCountable)).1 c
  have n1 : ∀ x ∈ T, ad D.L ℝ D.y₀ *ᵥ isAdicCompleteIdeal x ∈ submoduleInProof_2 T := fun x a => comapIdentityIffSubmodule.1 (by rw [comapIdentityIdentity_3, hT]; exact inlEqMvPolynomial _ y0Impl _ (hT ▸ comapIdentityIff_4.2 a))
  refine ⟨T, ⟨⟨⟨M.factorialBound.1.1, fun x a y b => comapIdentityIff_4.1 (by rw [comapIdentityIdentity_49, hT]; exact sub _ (hT ▸ comapIdentityIff_4.2 a) _ (hT ▸ comapIdentityIff_4.2 b)), n1⟩,
    fun Z a b => le Z a (im T _ (hT ▸ mem (.refl ℂ)) fun x i => comapIdentityIffSubmodule.2 (b ⟨n1 x i, _, rfl⟩))⟩,
    fun x a y b => comapIdentityIff_4.1 (by rw [comapIdentityIdentity_49, hT]; exact inlEqMvPolynomial _ (comapIdentityIff_4.2 a) _ (hT ▸ comapIdentityIff_4.2 b)), ?_, ?_⟩, ?_⟩
  · rw [← finrankIdentity_137, ← finrankIdentity_137, integralBoundIdentity, hT, show integralBound 𝔱 = (MatrixConditionCondition H).map P.mulVecLin from Submodule.ext fun x =>
      ⟨fun a => ⟨_, (M.aevalIff_3 _).1 ((pi x).symm ▸ a), pi x⟩, fun ⟨y, a, b⟩ => b ▸ (M.aevalIff_3 y).2 a⟩, hV, ← Submodule.map_inf _ inj,
      ← (equivMapOfInjective _ inj _).finrank_eq, ← (equivMapOfInjective _ inj _).finrank_eq, r.finrankLeMinpoly]
  · obtain ⟨Z, z, y, a, b⟩ : ∃ Z, matrixInProof_3.ValuationPrimesFinrankCondition D.y₀ 𝔱 Z ∧ ∃ y ∈ submoduleInProof_2 Z, (P⁻¹ *ᵥ comapIdentity y) finiteIndexInProof_14 ≠ 0 := by
      by_contra! z
      have := im ⊤ (LinearMap.ker (LinearMap.proj finiteIndexInProof_14 ∘ₗ P⁻¹.mulVecLin)) (toCMemIntegralBound.2 fun _ => trivial) fun x _ =>
        M.factorialBound.2.2.trans (iSup₂_le (a := ((LinearMap.ker (LinearMap.proj finiteIndexInProof_14 ∘ₗ P⁻¹.mulVecLin)).restrictScalars ℝ).comap
          ((Algebra.linearMap ℝ ℂ).compLeft _)) z) ⟨_, rfl⟩
      replace this : (P⁻¹ *ᵥ P *ᵥ evalIdentity finiteIndexInProof_14) finiteIndexInProof_14 = 0 := this
      rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec] at this
      simp at this
    exact fun x c => z.2.2.2 x (le Z z.1.1.2.1 (evalIdentityMemW M.σ (W := (integralBound Z).comap P.mulVecLin) (fun g i v j =>
      show P *ᵥ _ ∈ integralBound Z from colIdentity g v ▸ integralBoundMembership_4 z.2.1 _ ((M.aevalIff_3 g).2 i) _ j) (show P *ᵥ _ ∈ integralBound Z from (pi _).symm ▸ comapIdentityIffSubmodule.2 a) b w) c)
  rw [hT, hV, map_span]
  refine congrArg _ (Set.ext fun v => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨o | o | o, rfl⟩, rfl⟩
    exacts [⟨_, o.2, .inl rfl⟩, ⟨_, o.2, .inr (.inl rfl)⟩, ⟨_, o.2, .inr (.inr rfl)⟩]
  · rintro ⟨o, k, rfl | rfl | rfl⟩
    exacts [⟨_, ⟨.inl ⟨o, k⟩, rfl⟩, rfl⟩, ⟨_, ⟨.inr (.inl ⟨o, k⟩), rfl⟩, rfl⟩, ⟨_, ⟨.inr (.inr ⟨o, k⟩), rfl⟩, rfl⟩]

end PureShimura.PadicEtaleCharts.SplitTorusWeights
