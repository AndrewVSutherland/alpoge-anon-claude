import P.SiegelThetaBounds.MonodromyBounds.Nonnegative
import P.SiegelThetaBounds.MonodromyBounds.RowCoordinates

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.Ab
open PureShimuraBounds.H PureShimuraBounds.H.G
open PureShimuraBounds.K (Sc mulIdentity subgroupEquivEval)
variable {s : Sc} {D : Dt} {c c₁ c₂ i j : ℕ}
open Matrix Complex PureShimura.L PureShimura.Dt Filter
open PureShimura.N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition evalEqFderivGt expIdentity idealSpanIdentity_2 idealSpanIdentity mulIdentity_168 idealSpanEqMul mulEqX idealSpanIdentity_9)
open PureShimura.N.MatchScalarsInterMemTheory (prodMemF differentiableAtGtIntegral)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G (xLePow cardInProof_3 iffCast ofRealIff powBoundInProof_26)
section
variable {X : Type} {w : X → ℝ → Prop} {m : X → ℝ} (z : Z s D)
include z
theorem nonnegativePowTwoGt {ξ : X → MatrixMvPolynomialCondition D.n ℂ} (h : MvPolynomialSubmatrixIdentity s w 1 3 fun x => ad D.L ℂ (ξ x)) :
    (MvPolynomialSubmatrixIdentity s w 1 6 fun x => D.e2 (ξ x)) ∧ MvPolynomialSubmatrixIdentity s w 1 8 fun x => prodMemF (D.e2 (ξ x)) :=
  have := z.nonnegativeInProof
  have : MvPolynomialSubmatrixIdentity s w 1 6 fun x => D.e2 (ξ x) := by
    simp only [Dt.e2, pow_two]
    exact (MvPolynomialSubmatrixIdentity.ackMembership.add h).add ((h.submatrixIdentity h).smul (2 : ℂ)⁻¹)
  ⟨this, ((MvPolynomialSubmatrixIdentity.const z.toSubringInProof.2).submatrixIdentity this.algebraicIndependentEqZero).submatrixIdentity (.const z.toSubringInProof.1)⟩
theorem nonnegativeComapIdentityGt {y : X → MatrixMvPolynomialCondition D.n ℝ} (h : ∀ x B, w x B → ‖y x‖ ≤ s.R ∨ ‖y x‖ ≤ B) :
    (MvPolynomialSubmatrixIdentity s w 1 6 fun x => D.pm (y x)) ∧ MvPolynomialSubmatrixIdentity s w 1 6 fun x => D.natDegreeNeEval_2 (y x) := by
  have := z.nonnegativeInProof
  have e : ∀ y : MatrixMvPolynomialCondition D.n ℝ, ‖comapIdentity y‖ ≤ ‖y‖ := fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (norm_real _).trans_le (norm_le_pi_norm _ i)
  have h : MvPolynomialSubmatrixIdentity s w 1 3 fun x => D.ofRealIdentity_2 (y x) := .countableLeIntermediateField z fun x B _ p => (h x B p).imp (e _).trans (e _).trans
  have a := ((h.smul I).intermediateFieldGt (h.submatrixIdentity h)).smul (2 : ℂ)⁻¹
  have c := (((h.smul I).add (h.submatrixIdentity h)).smul (2 : ℂ)⁻¹).existsCharZeroIsAlgClosed
  simp only [← pow_two] at a c
  exact ⟨a, c⟩
theorem addGt_126 {y : X → MatrixMvPolynomialCondition D.n ℝ} (h : ∀ x B, w x B → ‖y x‖ ≤ s.R ∨ ‖y x‖ ≤ B) {v : X → FlipCondition D.n ℂ} (k : MvPolynomialSubmatrixIdentity s w m i v) (b : Bool) :
    MvPolynomialSubmatrixIdentity s w m (i + 9) fun x => detEqFromCols (y x) (v x) b := by
  have := z.nonnegativeInProof
  obtain ⟨a, c⟩ := nonnegativeComapIdentityGt z h
  cases b
  exacts [((a.submatrixIdentity k).r (MvPolynomialSubmatrixIdentity.ackMembership.intermediateFieldGt a)).up _, (((MvPolynomialSubmatrixIdentity.ackMembership.intermediateFieldGt c).submatrixIdentity k).r c).up _]
end
theorem coefficientNormPolynomialCondition (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (zzImpl : Z s D) : mulIdentityMatrix D (s.mvPolynomialInProof_3 25) := by
  have := zzImpl.nonnegativeInProof
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨a1, a2⟩ := nonnegativePowTwoGt zzImpl (MvPolynomialSubmatrixIdentity.countableLeIntermediateField zzImpl (w := fun (p : MatrixMvPolynomialCondition D.n ℝ × FlipCondition D.n ℝ × ℝ) _ => p.1 ∈ D.X ∧ Bd p.2.2 p.2.1)
    fun p B b h => .inl (zzImpl.co _ h.1))
  obtain ⟨b1Impl, b2Impl⟩ := nonnegativePowTwoGt zzImpl (MvPolynomialSubmatrixIdentity.countableLeIntermediateField zzImpl (w := fun (p : MatrixMvPolynomialCondition D.n ℝ × (Bool → FlipCondition D.n ℂ) × ℝ) B => p.1 ∈ D.X ∧ ‖p.1‖ ≤ B ∧
    ∀ b, Bd p.2.2 (p.2.1 b)) fun p B b h => .inl (zzImpl.co _ h.1))
  have b3Impl := addGt_126 zzImpl (y := Prod.fst) (fun p B h => .inr h.2.1) ((b1Impl.submatrixIdentity ((MvPolynomialSubmatrixIdentity.wt fun _ _ h => h.2.2 false).add
    ((MvPolynomialSubmatrixIdentity.ackMembership.intermediateFieldGt (nonnegativeComapIdentityGt zzImpl (y := fun _ => D.y₀) fun _ _ _ => .inl zzImpl.y0Impl).1).submatrixIdentity (.wt fun _ _ h => h.2.2 true)))).r b2Impl)
  have k1Impl := fun b => (addGt_126 zzImpl (y := fun _ => D.y₀) (fun _ _ _ => .inl zzImpl.y0Impl)
    ((a2.submatrixIdentity (.wt fun _ _ h => ofRealIff.2 h.2)).r a1) b).up 25
  have k2Impl := (((b3Impl false).add (b3Impl true)).smul 2).up 25
  unfold MvPolynomialSubmatrixIdentity PureShimuraBounds.H.ExpLieCondition at k1Impl k2Impl
  beta_reduce at k1Impl k2Impl
  intro z
  have g : submonoidInProof_3 (N.EventuallyNhdsIffBallGermTheory.subalgebraInProof_41 _) fun ξ => D.e2 ξ := ElimSubmonoidCondition.e2 fun i => ⟨.X i, fun _ => MvPolynomial.eval_X _⟩
  have v := ((((submonoidInProof_3.const (isKillingDistinct D.L ℂ)⁻¹).mul g.algebraicIndependentEqZero).mul (submonoidInProof_3.const (isKillingDistinct D.L ℂ))).mul (submonoidInProof_3.const (z.map ofReal))).mul g
  have p : ∀ b, submonoidInProof_3 (N.EventuallyNhdsIffBallGermTheory.subalgebraInProof_41 _) fun ξ => detEqFromCols D.y₀ (prodMemF (D.e2 ξ) * z.map ofReal * D.e2 ξ) b :=
    Bool.rec (((submonoidInProof_3.const _).mul v).mul (submonoidInProof_3.const _)) (((submonoidInProof_3.const _).mul v).mul (submonoidInProof_3.const _))
  choose Q hQ using p
  refine ⟨Q, fun y h => ?_⟩
  intro f
  obtain ⟨t1, t2, -⟩ := ((ch D).1 _ y0Impl).2 y h
  have u := (auImpl D).1 _ (((auImpl D).2.2 _ y0Impl).2.1 _ t1)
  have mvPolynomialIff := (((auImpl D).2.2 _ y0Impl).2.2.2 _ _ u t2).2.2
  rw [inv_eq_right_inv (differentiableAtGtIntegral u)] at mvPolynomialIff
  rw [show f = _ from funext fun b => Matrix.ext fun i j => hQ b i j _]
  refine ⟨fun e => funext (Bool.rec ((mvPolynomialIff _).1 (ofRealInProof_7 h e)).1 ((mvPolynomialIff _).1 (ofRealInProof_7 h e)).2),
    fun B μ b => ⟨fun q l => differentiableOnIdentity q (k1Impl l (y, z, μ) B b ⟨h, q⟩), fun q r => idealSpanOfRealHom ?_⟩⟩
  have := differentiableOnIdentity (r false) (k2Impl (y, _, μ) B b ⟨h, q, r⟩)
  rwa [← comapBound ((mvPolynomialIff (z.map ofReal - _)).2 ?_)] at this
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (prodMemF _), mul_eq_one_comm.1 (differentiableAtGtIntegral u), one_mul, mul_one]
  exact expIdentityMulIdentity y0Impl _
open Pointwise in
theorem coefficientNormInProof_11 (lv : F.CanonicalHeightsImpl) [mulIdentity s D.n 0] [mulIdentity s c₁ 9] [mulIdentity s c₂ 9] (hs : subgroupSubalgebra_3 D c₁) (hg : mulIdentityMatrix_3 D.n c₂) : matrixInProof_7 s 25 (mulIdentityMatrix_2 D) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  have : mulIdentity s e 12 := ⟨he ▸ subgroupEquivEval s _ _⟩
  obtain ⟨c₃, _, h₃⟩ := existsIsUnitFactorial_2 s (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (e * 2 + e * c₂)
  refine ⟨c₃ + c₁, ⟨subgroupEquivEval s _ _⟩, fun G _ ρ 𝒯 A B F hA hB η v sh hvImpl τ hτ _ h0 hη hw => ?_⟩
  have hSubmoduleEqSubmoduleMatrix : submoduleInProof_7 (ρ false) A⁻¹ B := fun a ha => by
    have h := sh a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact h.symm
  obtain ⟨hbdImpl, n, w, hn, hWLeD, li, sp⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB hvImpl hSubmoduleEqSubmoduleMatrix hSubmoduleEqSubmoduleMatrix
  have st : IsAlgebraicInlIdentityCondition (ρ false) (ρ false) (submonoidClosure (ρ false) (ρ false) A⁻¹ v) := fun γ => mulMemSubmonoidClosure (by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _)
  obtain ⟨sub, hW⟩ := linearIndependentMemSubmodule hWLeD sp
  have s0 : Stab (Dd (τ false) (τ false)) (submonoidClosure (ρ false) (ρ false) A⁻¹ v) := uMembership_2 _ _ (by
    rintro _ ⟨γ, -, rfl⟩
    exact proveClosedDistanceConstraints_2 lv F st hτ yMemSubmonoidClosure (by rw [h0]; exact zero_mem _) γ)
  have B1Impl : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ B1Impl (Nat.le_succ _)
  have hK := (hg _ (hB.trans (he ▸ bLePow_2 hB _) : 2 ≤ B ^ e)).1 n
    (fun i a => ((ρ false (w i)).1.1 * v * (ρ false (w i))⁻¹.1.1) a.1 a.2)
    (fun i a => (Int.norm_eq_abs _).symm.trans_le (xLePow (hbdImpl _ _ (hWLeD i)).1 hBe a.1 a.2))
    (li.map' (rowCoordinates _) (LinearMap.ker_eq_bot'.2 fun z hz => Matrix.ext fun p q => congrFun hz (p, q)))
  have caImpl : Continuous fun t : Bool → MatrixMvPolynomialCondition D.n ℝ => ad D.L ℝ (t false) :=
    (matrixInProof_14 D.L ℝ).continuous_of_finiteDimensional.comp (continuous_apply false)
  have K0 : 0 < 2 * (c₁ + 1) * (B ^ e) ^ c₂ := by positivity
  have all := valueEqZero_507 F.conn (u := fun t (p : Fin n × Fin D.n × Fin D.n) => Dd (t false) (t false)
      (spanInsert ((ρ false (w p.1)).1.1 * v * (ρ false (w p.1))⁻¹.1.1)) p.2.1 p.2.2) (continuous_pi fun p =>
    ((caImpl.matrix_mul continuous_const).sub (continuous_const.matrix_mul caImpl)).matrix_elem _ _) (one_div_pos.2 K0)
    (fun t ht b => by
      choose s hs using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hW.symm.trans (submoduleIdentity_59 _)).le
        (add_mem (F.key false false _ st t ht τ hτ _ (spanInsertMemSubmodule (sub ⟨i, rfl⟩))) (s0 _ (spanInsertMemSubmodule (sub ⟨i, rfl⟩)))))
      simp only [subIdentity_12] at hs
      refine funext fun p => congrFun₂ (small li (addIdentity_557 ((F.mem t ht).1 _)) hs (fun i => hK (s i) _ fun a => le_trans
        (le_of_eq (congrArg abs ?_)) ((norm_le_pi_norm _ (i, a)).trans b)) ?_ p.1) _ _
      · exact (Matrix.sum_apply a.1 a.2 _ _).symm.trans (congrFun₂ (hs i) a.1 a.2)
      · have : (n : ℝ) ≤ c₁ := Nat.cast_le.2 hn
        rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ K0]
        nlinarith [pow_pos (pow_pos (zero_lt_one.trans_le B1Impl) e) c₂]) hτ
    ((pi_norm_le_iff_of_nonneg (one_div_pos.2 K0).le).2 fun ⟨i, p, q⟩ => by
      obtain ⟨L, l1, l2Impl, expLeNorm⟩ := hWLeD i
      have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
        rw [List.length_reverse, List.length_map]; exact l1.trans (Nat.le_add_left _ _), fun a ha => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
          exact l2Impl b hb, by rw [← expLeNorm, List.prod_inv_reverse]⟩
      rw [map_inv] at h1
      obtain ⟨b1Impl, b2Impl⟩ := (hbdImpl _ _ (hWLeD i)).2 _ rfl
      have := cardInProof_3 (cardInProof_3 (iffCast.2 (xLePow b1Impl hBe)) h1) (iffCast.2 (xLePow b2Impl hBe)) p q
      refine ((congrArg (fun A : FlipCondition D.n ℝ => ‖A p q‖) (spanInsertIdentity_2 lv _ _ _ _ v)).symm.trans_le this).trans ((le_div_iff₀ K0).2
        (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans (pow_le_pow_right₀ B1Impl (Nat.le_add_right c₃ c₁)))
          ((norm_nonneg _).trans (h1 p q))).trans hη)))
      rw [pow_add, pow_mul, pow_mul]
      ring)
  exact fun t ht => uMembership_2 _ ⊥ (by
    rintro _ ⟨i, rfl⟩
    exact Matrix.ext fun p q => congrFun (all t ht) (i, p, q)) _ (hW.ge (spanInsertMemSubmodule yMemSubmonoidClosure))
end PureShimura.MonodromyBounds.Ab
