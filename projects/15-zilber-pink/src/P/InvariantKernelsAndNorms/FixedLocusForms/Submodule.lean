import P.InvariantKernelsAndNorms.TraceFormEmbeddings.SatApplyMemSpanImageOfMemSpan
import P.InvariantKernelsAndNorms.FixedLocusForms.SubMembershipSubringCondition
import P.PureShimuraVarieties.AdelicGaloisAction.MulIdentity
import P.PureShimuraVarieties.HermitianSymmetricDomains.CardGtPts

set_option autoImplicit false
noncomputable section
namespace PureShimura.NumberFieldLamCondition
open Matrix NumberField PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.A PureShimura.InvariantKernel.U PureShimura.FixedLocusForms PureShimura.FixedLocusForms.Bc PureShimura.FixedLocusForms.subInProof_13 Submodule
open GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory (memConnectedComponentInMemMem)
open E.TraceCompCommExtIffMulVecTheory (polynomialEqCastHom mvPolynomialIff_2)
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 subgroupInProof_4)
open NormedSpace (exp)
open scoped N.endInProof

variable {D' D E : Dt} {K' K : Type} [Field K'] [Field K] [NumberField K'] [NumberField K] {ρ' : K' →+* FlipCondition D'.n ℚ} {ρ : K →+* FlipCondition D.n ℚ}
  {ω : K →+* FlipCondition E.n ℚ} {j : K' →+* K} {α : Matrix (Fin D.n) (Fin D'.n) ℚ} {ι : Matrix (Fin E.n) (Fin D'.n) ℚ} {N X N' X' : ℕ}
  {β : FlipCondition D'.n ℚ} {g : FlipCondition E.n ℚ}
theorem denIdentityRankMulEqLeftOfIsUnit (b : PrimeMatrixCondition D' E ι N X) (i : D'.subsemiringDep D' β) (d : DenMatrixCondition N' β) : PrimeMatrixCondition D' E (ι * β) (N * N') X :=
  ⟨denIdentity b.1 d, (rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 (mvPolynomialIdentity.1 i.1))).trans b.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, b.2.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y m => by
    change matrixInProof_4 (ι * β) *ᵥ y ∈ _
    rw [mulIdentity_4, ← mulVec_mulVec]; exact b.2.2.2.1 _ (i.2.2.2 y m), b.2.2.2.2.1, b.2.2.2.2.2.trans (span_mono fun _ ⟨w, x, c, e⟩ =>
      ⟨w, β⁻¹ *ᵥ x, c, by rw [mulVec_mulVec _ (ι * β), Matrix.mul_assoc, projectiveVarieties i, Matrix.mul_one, e]⟩)⟩
theorem matrixMemSubgroup (b : PrimeMatrixCondition D' E ι N X) (x : submoduleZModEqCol ι g β) (m : matrixInProof_6 β ∈ subgroupInProof_4 D') : matrixInProof_6 g ∈ subgroupInProof_4 E := by
  obtain ⟨k, k1Impl, k2Impl⟩ := vMemW (P := fun h => ∃ k ∈ subgroupInProof_4 E, ∀ v, k *ᵥ matrixInProof_4 ι *ᵥ v = matrixInProof_4 ι *ᵥ h *ᵥ v) ⟨1, oneMemSubgroup, by simp⟩
    (fun h u ⟨k, p, q⟩ => ⟨_, mulMemSubgroup p (expMemSubgroup (matrixInProof_4 ι *ᵥ u)), fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← expIdentity_59 (matrixIdentity_386 b.2.2.1 u), q]⟩) _ m
  refine (congrArg (· ∈ subgroupInProof_4 E) (show k = matrixInProof_4 g from mvPolynomialInProof_5 fun v => (submoduleIff (U := ⊤) (W := LinearMap.eqLocus k.mulVecLin (matrixInProof_4 g).mulVecLin)).2 (fun v _ =>
    gen b (P := ((LinearMap.eqLocus k.mulVecLin (matrixInProof_4 g).mulVecLin).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _))
      (fun w c u => ?_) v) yMemSubmodule)).mp k1Impl
  change k *ᵥ isAdicCompleteIdeal _ = matrixInProof_4 g *ᵥ isAdicCompleteIdeal _
  rw [matrixIdentity_8, x.valuationStrictBound c, ← matrixIdentity_8 w, ← matrixIdentity_8 w, mulVec_mulVec, ← mulIdentity_531 k1Impl (submoduleFgSpanIffFgSpanFinset c), ← mulVec_mulVec, ← matrixIdentity_8 ι, k2Impl, ← matrixIdentity_8 ι, ← matrixIdentity_8 β]
  rfl
theorem existsAevalIff (w : MemPtsSubMembershipCondition) (z : ContainsSpecialLinearCardCondition_4) (n : ℕ) : ∃ c, ∀ (D' E : Dt) ι X W y, SubringLamCondition n W D' → SubringLamCondition n W E → PrimeMatrixCondition D' E ι 1 X → PureShimura.W.submoduleAddSubmonoid D' W y →
    PureShimura.W.submoduleAddSubmonoid E (W ^ c) (aevalIff_2 ι y) := by
  obtain ⟨c, p⟩ := aevalIffEqSubmodule w z n
  obtain ⟨d, q⟩ := existsSubmoduleSpan_2 w z n
  refine ⟨(n + c + 1) * d, fun D' E ι X W y o' o b s => ?_⟩
  obtain ⟨S, s1, s2, s3Impl⟩ := p D' W y (isAlgebraicIff 1) o' s (subsemiringDep_4 (M := 3) (one_mem _)).1 (impDenIdentity (mvPolynomialMemCastRingHom _) (one_le_two.trans o.2.2.2))
    (by simp [aevalIff_2, isAlgebraicIff])
  obtain ⟨A, rfl⟩ := zeroLocusSubsetClosure b.1
  have m := b.2.2.2.1 y s.1.1
  rw [pow_mul]
  refine q E _ _ ((matrixInProof_4 (idealEqTop A)).mulVecLin '' S) (o.mono (Nat.le_self_pow (by omega) W)) m ?_ ?_ ((span_image (matrixInProof_4 (idealEqTop A)).mulVecLin).ge (mem_map_of_mem s3Impl))
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨⟨u, rfl⟩, t⟩ := s1 h
    refine ⟨⟨A *ᵥ u, (cardIdentityCast A u).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm))⟩, ?_⟩
    rw [← matrixIdentity_37] at t ⊢
    refine (le_mul_of_one_le_left (valueNonneg_24 m _) (Nat.one_le_cast.2 (valuationIdentity_7 o'.2.1))).trans ((matrixEqMul_21 o'.2.1 o.2.1 b y _).trans_le ?_)
    rw [Nat.cast_pow]
    exact (forallFinTwoSignIdentityMap o.starIdentity (powBoundInProof_40 o.1 o.starIdentity) t (valueNonneg_24 s.1.1 _)).trans (idealBound o.starIdentity (Nat.le_succ _))
  · rintro _ ⟨a, h, rfl⟩ _ ⟨a', h', rfl⟩
    exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (matrixIdentity_386 b.2.2.1 a).symm).trans ((mulVec_mulVec _ _ _).symm.trans
      ((congrArg _ ((s2 a h).2 a' h')).trans (mulVec_zero _))))
variable (ω ι) in
def submoduleInProof_19 : Prop := Set.range zeroLocusGt = (span ℤ {v | ∃ (b : 𝓞 K) (x : MatrixMvPolynomialCondition D'.n ℤ), v = ω b *ᵥ ι *ᵥ zeroLocusGt x} : Set (MatrixMvPolynomialCondition E.n ℚ))
theorem denDvdQ_4 (r : Set.range ω = TrdegOverCondition_2 E) (l : submoduleInProof_19 ω ι) (x : submoduleZModEqCol ι g β) {q : ℕ} (d : ∀ i k, (β i k).den ∣ q) : ∀ i k, (g i k).den ∣ q :=
  weierstrassPIdentity (fun x => l.le ⟨x, rfl⟩) (by
    rintro _ ⟨b, u, rfl⟩
    obtain ⟨y, e⟩ := natDegreeBound d u
    rw [x.valuationStrictBound (r.le ⟨_, rfl⟩), ← mulVec_smul, ← mulVec_smul]
    exact l.ge (subset_span ⟨b, y, congrArg (_ *ᵥ ι *ᵥ ·) e.symm⟩))
theorem impRange (r : Set.range ω = TrdegOverCondition_2 E) (l : submoduleInProof_19 ω ι) (x : submoduleZModEqCol ι g β) (d : DenMatrixCondition N β) : DenMatrixCondition N g :=
  d.imp fun _ k => ⟨k.1, k.2.1, denDvdQ_4 r l x k.2.2⟩
variable (s : IsStarProjectionCondition D') (r' : Set.range ρ' = TrdegOverCondition_2 D')
include s r'
theorem elimInProof_5 (r : Set.range ρ = TrdegOverCondition_2 D) (b : PrimeMatrixCondition D' D α N X) (h : ∀ x, α * ρ' x = ρ (j x) * α) : BoundedDegreeCondition_3 ρ' ρ j α :=
  ⟨finrankLeMinpoly.1 b.2.1, h, fun _ p => gen b fun w c x => by obtain ⟨f, rfl⟩ := r.ge c; exact p f x, fun t p =>
    let ⟨_, k⟩ := Bc.ext s (s := t) fun w c => by obtain ⟨f, rfl⟩ := r'.ge c; exact p f
    (k D α N X b).imp fun _ q => ⟨q.1, fun f => q.2.1 _ (r.le ⟨f, rfl⟩)⟩⟩
theorem adjoinEqTrdeg_2 (r : Set.range ρ = TrdegOverCondition_2 D) (b : PrimeMatrixCondition D' D α N X) : ∃ j : K' →+* K, ∀ x, α * ρ' x = ρ (j x) * α :=
  have : Nonempty (Fin D'.n) := ⟨⟨0, valuationIdentity_7 s⟩⟩
  supIdentity (v := 1) (fun z => one_ne_zero (finrankLeMinpoly.1 b.2.1 (z.trans (mulVec_zero α).symm))) fun x => by
    obtain ⟨w, c, e⟩ := mulIdentity_102 s b (r'.le ⟨x, rfl⟩)
    obtain ⟨f, rfl⟩ := r.ge c
    exact ⟨f, e⟩
variable (q : Set.range ω = TrdegOverCondition_2 E) (b : PrimeMatrixCondition D' E ι N X) (h : ∀ x, ι * ρ' x = ω (j x) * ι)
include q b h
theorem subringMembership (r : Set.range ρ = TrdegOverCondition_2 D) (a : PrimeMatrixCondition D' D α N' X') (k : ∀ x, α * ρ' x = ρ (j x) * α) :
    ∃ η, E.subsemiringDep D η ∧ η * ι = α ∧ ∀ f, η * ω f = ρ f * η := by
  have B := elimInProof_5 s r' q b h
  obtain ⟨η, e1, e2, rfl, e4⟩ := injectiveEqCard B (elimInProof_5 s r' r a k)
  have c : ∀ f, ω f ∈ TrdegOverCondition_2 E := fun f => q.le ⟨f, rfl⟩
  have c' : ∀ f, ρ f ∈ TrdegOverCondition_2 D := fun f => r.le ⟨f, rfl⟩
  have m : ∀ x, η * ad E.L ℚ x = ad D.L ℚ (η *ᵥ x) * η := B.gen (LinearMap.eqLocus (mulLinearMap ℚ η ∘ₗ matrixInProof_14 E.L ℚ)
    ((mulLinearMap ℚ).flip η ∘ₗ matrixInProof_14 D.L ℚ ∘ₗ η.mulVecLin)) fun f u => show η * ad E.L ℚ _ = ad D.L ℚ (η *ᵥ _) * η by
      rw [polynomialEqCastHom (mvPolynomialIff_2.2 (c f)), mulVec_mulVec _ η, e4, ← mulVec_mulVec, polynomialEqCastHom (mvPolynomialIff_2.2 (c' f)), ← Matrix.mul_assoc, e4,
        Matrix.mul_assoc, Matrix.mul_assoc, mulVec_mulVec]
      refine congrArg _ (B.ext fun g => ?_)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (ω g), ← c g, Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc η, e4, Matrix.mul_assoc,
        ← Matrix.mul_assoc η, a.2.2.1, ← Matrix.mul_assoc, c' g, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc η, e4,
        Matrix.mul_assoc]
  refine ⟨η, ⟨finrankLeMinpoly.2 e1, by simpa using e2, m, fun x p => ?_⟩, rfl, e4⟩
  obtain ⟨v, -, rfl, -⟩ := vIdentity_3 (b.2.2.2.1 _ memConnectedComponentInMemMem) p
  refine (congrArg (· ∈ D.X) (expIdentity_59 (matrixIdentity_386 m v) _)).mpr (expMembership _ ?_)
  exact (congrArg (· ∈ D.X) ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) (mulIdentity_4 η ι).symm))).mpr (a.2.2.2.1 _ memConnectedComponentInMemMem)
theorem mvPolynomialEqT (i : D'.subsemiringDep D' β) (d : DenMatrixCondition N' β) (c : ∀ w ∈ TrdegOverCondition_2 D', w * β = β * w) : ∃ g, E.subsemiringDep E g ∧ submoduleZModEqCol ι g β :=
  (subringMembership s r' q b h q (denIdentityRankMulEqLeftOfIsUnit b i d) fun x => by rw [Matrix.mul_assoc, ← c _ (r'.le ⟨x, rfl⟩), ← Matrix.mul_assoc, h, Matrix.mul_assoc]).imp
    fun g p => ⟨p.1, p.2.1, fun w m => by obtain ⟨f, rfl⟩ := q.ge m; exact (p.2.2 f).symm⟩
theorem maxIdentity (l : submoduleInProof_19 ω ι) {M : ℕ} (m0 : 0 < M) (d : 3 ∣ M) : ∀ γ' ∈ D'.subMembership M, ∃ γ ∈ E.subMembership M, isAlgebraicIff γ * ι = ι * isAlgebraicIff γ' := fun γ m => by
  obtain ⟨i, B, e⟩ := subsemiringDep_4 m
  obtain ⟨g, g1, g2⟩ := mvPolynomialEqT s r' q b h i (mvPolynomialMemCastRingHom _) (mulIdentity_85 d m)
  obtain ⟨g', -, continuousLinearMapInProof⟩ := mvPolynomialEqT s r' q b h (subsemiringDep_4 (inv_mem m)).1 (mvPolynomialMemCastRingHom _) (mulIdentity_85 d (inv_mem m))
  have z : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨γ₁, p, rfl⟩ := gIdentity_30 (M := M) g1.2.2 (submoduleZModEqCol.eq b (g2.mul continuousLinearMapInProof) .ackMembership (invEqRightInvSubMembershipEq γ).1) (impRange q l continuousLinearMapInProof (mvPolynomialMemCastRingHom _))
    (impRange q l ((g2.intermediateFieldGt .ackMembership).smul (M : ℚ)⁻¹) (by rw [e, add_sub_cancel_left, inv_smul_smul₀ z]; exact mvPolynomialMemCastRingHom B))
    (by rw [smul_inv_smul₀ z, add_sub_cancel])
  exact ⟨γ₁, p, g2.1⟩
theorem matrixEqCard (l : submoduleInProof_19 ω ι) {t' l' t} {B : ℕ} (e : t * ι = ι * t') (f : KInProof D' B t' l') : ∃ l, KInProof E B t l ∧ l * ι = ι * l' := by
  obtain ⟨β, ⟨i, m, d⟩, f⟩ := f
  obtain ⟨g, g1, g2⟩ := mvPolynomialEqT s r' q b h i d (aIdentity_21 m)
  have u : g * t * g⁻¹ * g = g * t := by rw [Matrix.mul_assoc, mul_eq_one_comm.1 (projectiveVarieties g1), Matrix.mul_one]
  refine ⟨_, ⟨g, ⟨g1, matrixMemSubgroup b g2 m, impRange q l g2 d⟩, u⟩, ?_⟩
  rw [← Matrix.mul_one l', ← projectiveVarieties i, ← Matrix.mul_assoc l', f, ← Matrix.mul_assoc ι, ← Matrix.mul_assoc ι, ← g2.1, Matrix.mul_assoc g ι,
    ← e, ← Matrix.mul_assoc g t]
  conv_rhs => rw [← u, Matrix.mul_assoc _ g, g2.1, Matrix.mul_assoc, Matrix.mul_assoc ι, projectiveVarieties i, Matrix.mul_one]
omit s r' q b h
theorem cardEqAlgebraMap (w : MemPtsSubMembershipCondition) (z : ContainsSpecialLinearCardCondition_4) (mulIdentity_9 : SubMembershipSubringCondition) : InvariantKernel.ForAllDataIdealCondition := fun n => by
  classical
  obtain ⟨c, sp⟩ := existsAevalIff w z n
  refine ⟨((n + 1) * n + 1) * (c + 1), fun D D' X l s s' k' => ?_⟩
  by_cases ne : ¬ ∃ α N, PrimeMatrixCondition D' D α N X
  · exact ⟨∅, 1, 1, Nat.zero_le _, one_pos, Nat.one_le_pow _ _ (by omega), one_pos, (valuationIdentity_7 s).trans_le l,
      fun α N b => (ne ⟨α, N, b⟩).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨α₀, N₀, b₀⟩ := not_not.1 ne
  have l' : D'.n ≤ D.n := b₀.2.1.ge.trans (rank_le_height _)
  obtain ⟨K, _, _, _, ρ, r, k1Impl, k2Impl, k3, k4⟩ := detIdentity_2 s
  obtain ⟨K', _, _, -, ρ', r', k5, -⟩ := detIdentity_2 s'
  have : Nonempty (Fin D'.n) := ⟨⟨0, valuationIdentity_7 s'⟩⟩
  have lieLeNorm := Function.leftInverse_invFun ρ'.injective
  choose E ι Y ω e1 _ e2 e3Impl e4 e5 e6 using fun j : K' →+* K => E.TraceCompCommExtIffMulVecTheory.rangeEqIdeal s' (j ∘ Function.invFun ρ')
    (by rw [← ρ'.map_one, Function.comp, lieLeNorm, map_one]) fun a p a' p' => by
      obtain ⟨x, rfl⟩ := r'.ge p
      obtain ⟨x', rfl⟩ := r'.ge p'
      simp only [← map_add, ← map_mul, Function.comp, lieLeNorm _, and_self]
  replace e5 : ∀ j x, ι j * ρ' x = ω j (j x) * ι j := fun j x => by simpa only [Function.comp, lieLeNorm _] using e5 j _ (r'.le ⟨x, rfl⟩)
  obtain ⟨_, cd⟩ := subtypeEqAeval K' K
  have casesZero : ∀ {a : ℤ}, |a| ≤ X → a.natAbs ≤ X + 2 := fun p => by rw [Int.abs_eq_natAbs] at p; omega
  have up : ∀ {W a b : ℕ}, a ≤ b → (W + 2) ^ a ≤ (W + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have u1 : ∀ W a : ℕ, W + 2 ≤ (W + 2) ^ (a + 1) := fun W a => Nat.le_self_pow (by omega) _
  have primrecGtUnpair : ∀ W : ℕ, (W + 2) ^ ((n + 1) * n + 1) ≤ (W + 2) ^ (((n + 1) * n + 1) * (c + 1)) := fun W => up (Nat.le_mul_of_pos_right _ c.succ_pos)
  refine ⟨(Finset.univ.filter fun j => (E j).n = D.n).image fun j => ⟨E j, ι j⟩, (isKillingDistinct D.L ℤ).det.natAbs, D.n / D'.n,
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans (cd.trans (k5.trans (l'.trans l)))), Int.natAbs_pos.2 k3,
    (casesZero b₀.2.2.2.2.1).trans ((u1 _ _).trans (primrecGtUnpair X)), Nat.div_pos l' (valuationIdentity_7 s'), (Nat.div_le_self _ _).trans l, fun α N b d => ?_, fun p m => ?_⟩
  · obtain ⟨j, hj⟩ := adjoinEqTrdeg_2 s' r' r b
    obtain ⟨η, i, rfl, t⟩ := subringMembership s' r' (e4 j) (e2 j) (e5 j) r b hj
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, i.2.1⟩), η, i, rfl, weierstrassPIdentity (fun x => (e6 j).le ⟨x, rfl⟩) ?_⟩
    rintro _ ⟨a, x, rfl⟩
    obtain ⟨y, e⟩ := natDegreeBound d x
    obtain ⟨A, f⟩ := k4 _ ((isKillingDistinct D.L ℤ).det.sign • a).isIntegral_coe
    refine ⟨A *ᵥ y, (mapMatrixIdentity_7 (Int.castRingHom ℚ) A y).trans ((congrArg₂ _ f e).trans ?_)⟩
    rw [mulVec_mulVec _ η, t, ← mulVec_mulVec _ (ρ _) η, mulVec_mulVec _ η, map_zsmul (algebraMap _ K), smul_smul, Int.mul_sign_self, map_zsmul,
      smul_mulVec, mulVec_smul, Nat.cast_mul, mul_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ (Int.natAbs _)]
    rfl
  obtain ⟨j, m', rfl⟩ := Finset.mem_image.1 m
  replace m := (Finset.mem_filter.1 m').2
  have y1Impl : ∀ B, |(isKillingDistinct (E j).L ℤ).det| ≤ ((X + B + 2) ^ ((n + 1) * n + 1) : ℕ) := fun B => (e2 j).2.2.2.2.1.trans (Nat.cast_le.2 ((e3Impl j).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul (k2Impl.trans ((Nat.pow_le_pow_left (casesZero b₀.2.2.2.2.1) _).trans (up (k1Impl.trans l)))) (casesZero k')) _).trans
      ((pow_mul (X + 2) (n + 1) _).ge.trans ((up ((Nat.mul_le_mul_left _ (m.trans_le l)).trans (Nat.le_succ _))).trans
        (Nat.pow_le_pow_left (by omega) _))))))
  rw [show D.n / D'.n = (E j).n / D'.n by rw [m]]
  refine ⟨e1 j, m, ⟨(e2 j).1, (e2 j).2.1, (e2 j).2.2.1, (e2 j).2.2.2.1, (y1Impl 0).trans (Nat.cast_le.2 (primrecGtUnpair X)), (e2 j).2.2.2.2.2⟩,
    fun t' t B l₀ y x f e p => ?_, (mulIdentity_9 _ D' _ 1 _ (e1 j) s' (e2 j)).imp fun J p => ⟨p.1, fun M k r z Δ a =>
      ⟨fun i => p.2.1 M M k _ a.pos.2.2.1 (maxIdentity s' r' (e4 j) (e2 j) (e5 j) (e6 j) a.pos.2.1 a.pos.2.2.1) (a.isHomogeneousIdentity i),
        fun M' k' f => p.2.2 M k r z Δ M' k' f a⟩⟩⟩
  obtain ⟨l₁, ⟨g, ⟨g1, g2, continuousLinearMapInProof⟩, subgroupInProof_2⟩, decayLog⟩ := matrixEqCard s' r' (e4 j) (e2 j) (e5 j) (e6 j) (x 0).1 f
  have t := u1 (X + B) ((n + 1) * n)
  refine ⟨l₁, ⟨g, ⟨g1, g2, impDenIdentity continuousLinearMapInProof (le_trans (by omega) (primrecGtUnpair _))⟩, subgroupInProof_2⟩, ?_, impGcongrSubset (sp D' _ _ _ _ y
    ⟨l'.trans l, s', k'.trans (Nat.cast_le.2 (by omega)), by omega⟩ ⟨m.trans_le l, e1 j, y1Impl B, by omega⟩ (e2 j) (impGcongrSubset p (by omega)))
    ((pow_mul _ _ _).ge.trans (up (Nat.mul_le_mul_left _ c.le_succ)))⟩
  change matrixInProof_4 l₁ *ᵥ matrixInProof_4 (ι j) *ᵥ y = _
  rw [mulVec_mulVec, ← mulIdentity_4, decayLog, mulIdentity_4, ← mulVec_mulVec]
  exact congrArg _ e

end PureShimura.NumberFieldLamCondition
