import P.PureShimuraVarieties.ShimuraDatumOperations.Hpull
import P.PureShimuraVarieties.LieLattices.IMulIHconn
import P.SiegelModularVarieties.BoundedRealizations.FillMetric
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.MixedShimuraVarieties.LieAlgebraLifts.VecMulVecToR
import P.PureShimuraVarieties.ShimuraDatumOperations.ResidualByPow

set_option autoImplicit false
noncomputable section
namespace MixedShimura.A
open Matrix PureShimura PureShimura.L
open SiegelModularVarieties (idealMvPowerSeries_2)
open SiegelModularVarieties.SequenceOfBlowupsCondition (SubmoduleSubmonoidMatrixCondition_5 NotInPrimeSubalgebraCondition)
open OptimalSubvarieties.UniformizingMaps (cardIdentity_2)
open PureShimura.MonodromyFramework (inrIdentitySubmodule MvPolynomialSubgroupMemZeroLocusData castMatrixMatrix)
open PureShimura.MonodromyFramework.IsLeastCondition (isForm idealSpan_2 idealSpanIdentity_16 idealSpanIdentity_17)

section
variable {p : Type} [Fintype p] [DecidableEq p]
theorem mulEqSum_21 {R : Type} [CommRing R] (A b A' : Matrix p p R) (i k : p) : (A * b * A') i k = ∑ l, ∑ m, b l m * (A i l * A' m k) := by
  simp only [mul_apply, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
theorem singleEqMul_10 {R : Type} [CommRing R] (A A' : Matrix p p R) (i l m k : p) : (A * single l m (1 : R) * A') i k = A i l * A' m k := by
  simp [mulEqSum_21, single_apply, ite_and]
theorem sumEqMatrix_8 {ι : Type} [Fintype ι] (c : ι → ℂ) (A A' : ι → Matrix p p ℂ) (b : Matrix p p ℂ) (i k : p) :
    (∑ t, c t • (A t * b * A' t - b)) i k =
      ∑ l, ∑ m, b l m * ∑ t, c t * (A t i l * A' t m k - (1 : Matrix p p ℂ) i l * (1 : Matrix p p ℂ) m k) := by
  have e := mulEqSum_21 1 b 1 i k
  rw [mul_one, one_mul] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, mulEqSum_21, smul_eq_mul]
  simp only [e, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
def isAlgebraicIff (A : Matrix p p ℤ) : Matrix p p ℚ := A.map Int.cast

theorem sMemEval (E : Dt) {ι : Type} [Group ι] (Γ : Subgroup ι) (ρ : ι →* Matrix p p ℤ) (r : MatrixMvPolynomialCondition E.n ℚ →ₗ[ℚ] Matrix p p ℚ)
    (K : MatrixMvPolynomialCondition E.n ℝ → Matrix p p ℝ) (tendstoGtAtTop : Function.Injective r) (r1 : ∀ x y, r (ad E.L ℚ x *ᵥ y) = r x * r y - r y * r x)
    (r2 : ∀ (f : ℝ →ₗ[ℚ] ℚ) y, f.mapMatrix (K y) = r (f ∘ y)) {B : Set (MatrixMvPolynomialCondition E.n ℝ)} (h1 : B ⊆ E.X)
    (h2 : ∀ γ ∈ Γ, ∀ y ∈ B, ∃ y' ∈ B, K y' = cardIdentity_2 (ρ γ) * K y * cardIdentity_2 (ρ γ⁻¹))
    (h3 : ∀ y ∈ B, ∀ y' ∈ B, ∃ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, i ∈ Γ) ∧ ∀ b,
      (K y - K y') * b - b * (K y - K y') = ∑ i ∈ s, c i • (cardIdentity_2 (ρ i) * b * cardIdentity_2 (ρ i⁻¹) - b)) :
    ∃ U, (∀ y ∈ B, E.SubSubmoduleCondition U y ∧ B ⊆ E.submoduleSubmodule U y) ∧ ∀ x ∈ U, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → ι), (∀ i, γ i ∈ Γ) ∧ ∀ i l m k,
      ∑ t, c t * (ρ (γ t) i l * ρ (γ t)⁻¹ m k - ρ 1 i l * ρ 1 m k) = r x i l * ρ 1 m k - ρ 1 i l * r x m k := by
  let cjImpl : ι → Module.End ℚ (Matrix p p ℚ) := fun γ => LinearMap.mulLeftRight ℚ (isAlgebraicIff (ρ γ), isAlgebraicIff (ρ γ⁻¹))
  let T : MatrixMvPolynomialCondition E.n ℚ →ₗ[ℚ] Module.End ℚ (Matrix p p ℚ) := (LinearMap.mul ℚ _ - (LinearMap.mul ℚ _).flip) ∘ₗ r
  have hT : ∀ x b, T x b = r x * b - b * r x := fun _ _ => rfl
  have hc : ∀ γ b, (cjImpl γ - 1) b = isAlgebraicIff (ρ γ) * b * isAlgebraicIff (ρ γ⁻¹) - b := fun _ _ => rfl
  have mu : ∀ A A' : Matrix p p ℤ, isAlgebraicIff (A * A') = isAlgebraicIff A * isAlgebraicIff A' := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
  have c1 : ∀ γ δ, cjImpl (γ * δ) = cjImpl γ * cjImpl δ := fun γ δ => LinearMap.ext fun b => by
    show isAlgebraicIff (ρ (γ * δ)) * b * isAlgebraicIff (ρ (γ * δ)⁻¹) = isAlgebraicIff (ρ γ) * (isAlgebraicIff (ρ δ) * b * isAlgebraicIff (ρ δ⁻¹)) * isAlgebraicIff (ρ γ⁻¹)
    simp only [_root_.mul_inv_rev, map_mul, mu, mul_assoc]
  obtain ⟨𝒜, hA⟩ : ∃ 𝒜, 𝒜 = Submodule.span ℚ ((fun γ => cjImpl γ - 1) '' Γ) := ⟨_, rfl⟩
  have a0 : ∀ γ ∈ Γ, cjImpl γ - 1 ∈ 𝒜 := fun γ h => hA ▸ Submodule.subset_span ⟨γ, h, rfl⟩
  have a1 : 𝒜 * 𝒜 ≤ 𝒜 := by
    conv_lhs => rw [hA, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨δ, hδ, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (a0 _ (mul_mem hγ hδ)) (a0 γ hγ)) (a0 δ hδ)
    rw [c1, show cjImpl γ * cjImpl δ - 1 - (cjImpl γ - 1) - (cjImpl δ - 1) = (cjImpl γ - 1) * (cjImpl δ - 1) by noncomm_ring] at this
    exact this
  let q : Matrix p p ℚ →+* Matrix p p ℝ := (Rat.castHom ℝ).mapMatrix
  have q0 : ∀ A, cardIdentity_2 A = q (isAlgebraicIff A) := fun A => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  have q1Impl : ∀ (f : ℝ →ₗ[ℚ] ℚ) A M, f.mapMatrix (q A * M) = A * f.mapMatrix M := fun f A M => Matrix.ext fun i k =>
    (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => isForm f (M j k) (A i j))
  have q2Impl : ∀ (f : ℝ →ₗ[ℚ] ℚ) A M, f.mapMatrix (M * q A) = f.mapMatrix M * A := fun f A M => Matrix.ext fun i k =>
    (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => (congrArg f (mul_comm _ _)).trans
      ((isForm f (M i j) (A j k)).trans (mul_comm _ _)))
  have q3Impl : ∀ (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) A, f.mapMatrix (t • q A) = f t • A := fun f t A =>
    Matrix.ext fun i j => (congrArg f (mul_comm t (A i j))).trans ((isForm f t _).trans (mul_comm _ _))
  have q4Impl : ∀ (f : ℝ →ₗ[ℚ] ℚ) y y', r (f ∘ (y - y')) = r (f ∘ y) - r (f ∘ y') := fun f y y' =>
    (congrArg r (funext fun i => map_sub f _ _)).trans (map_sub r _ _)
  have v1 : ∀ y ∈ B, ∀ y' ∈ B, ∀ f : ℝ →ₗ[ℚ] ℚ, f ∘ (y - y') ∈ 𝒜.comap T := fun y hy y' hy' f => by
    obtain ⟨s, c, b1Impl, b2Impl⟩ := h3 y hy y' hy'
    have : T (f ∘ (y - y')) = ∑ i ∈ s, f (c i) • (cjImpl i - 1) := LinearMap.ext fun b => by
      have e := congrArg f.mapMatrix (b2Impl (q b))
      simp only [q0, ← map_mul, ← map_sub q, map_sub f.mapMatrix, map_sum, q1Impl, q2Impl, q3Impl, r2] at e
      simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply, hc, q4Impl, e]
    rw [Submodule.mem_comap, this]
    exact sum_mem fun i hi => 𝒜.smul_mem _ (a0 _ (b1Impl i hi))
  refine ⟨𝒜.comap T, fun y hy => ⟨⟨h1 hy, fun x hx x' hx' => ?_, fun x hx => toRMemSubmodule.2 fun f => ?_⟩,
    fun y' h => ⟨h1 h, toRMemSubmodule.2 (v1 _ h _ hy)⟩⟩, fun x hx => ?_⟩
  · rw [Submodule.mem_comap, show T (ad E.L ℚ x *ᵥ x') = T x * T x' - T x' * T x from LinearMap.ext fun b => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hT, r1]
      noncomm_ring]
    exact sub_mem (a1 (Submodule.mul_mem_mul hx hx')) (a1 (Submodule.mul_mem_mul hx' hx))
  · rw [matrixIdentityMapNegEq, mulVecDotProductEq]
    obtain ⟨w, b1Impl, b2Impl⟩ := (hA.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨y', c2, c3Impl⟩ := h2 γ hγ y hy
      refine ⟨_, v1 _ c2 y hy f, ?_⟩
      rw [q4Impl, ← r2 f y', c3Impl, q0, q0, q2Impl, q1Impl, r2]
      rfl)) : 𝒜 ≤ ((𝒜.comap T).map r).comap (LinearMap.applyₗ (r (f ∘ y)))) hx
    exact neg_mem (tendstoGtAtTop (b2Impl.trans ((hT x _).trans (r1 x _).symm)) ▸ b1Impl)
  · obtain ⟨n, c, t, ht⟩ := Submodule.mem_span_set'.1 (hA.le hx)
    choose γ g1 g2 using fun i => (t i).2
    refine ⟨n, fun i => c i, γ, g1, fun i l m k => ?_⟩
    have o : isAlgebraicIff (ρ 1) = 1 := (congrArg isAlgebraicIff (map_one ρ)).trans (Matrix.map_one _ Int.cast_zero Int.cast_one)
    have e : ∑ t, c t • (isAlgebraicIff (ρ (γ t)) * single l m 1 * isAlgebraicIff (ρ (γ t)⁻¹) - isAlgebraicIff (ρ 1) * single l m 1 * isAlgebraicIff (ρ 1)) =
        r x * single l m 1 * isAlgebraicIff (ρ 1) - isAlgebraicIff (ρ 1) * single l m 1 * r x := by
      rw [o, mul_one, mul_one, one_mul, ← hT, ← ht, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [← g2]; rfl
    have e' := congrArg (fun M => ((M i k : ℚ) : ℂ)) e
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, singleEqMul_10, smul_eq_mul, isAlgebraicIff, map_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_intCast] using e'
end

theorem differentialEqAevalAeval {D : Dt} {k : CoeffConstantZeroCondition D.n} (e : D.aevalEqPolynomial k = k) (H : ℕ → Submodule ℂ (FlipCondition D.n ℂ))
    (h : ∀ a ∈ k, ∀ s, ∀ b ∈ H s, idealSpan_2 ℂ (ad D.L ℚ a) * b - b * idealSpan_2 ℂ (ad D.L ℚ a) ∈ H (s + 1)) (m : ℕ) :
    ∀ a ∈ k, ∀ s, ∀ b ∈ H s, idealSpan_2 ℂ (ad D.L ℚ a) * b - b * idealSpan_2 ℂ (ad D.L ℚ a) ∈ H (s + 1 + m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro a ha s b hb
    induction e.ge ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, h1, a', h2, rfl⟩ := hx
      have := sub_mem (h a h1 _ _ (ih a' h2 s b hb)) (Nat.add_right_comm _ 1 m ▸ ih a' h2 _ _ (h a h1 s b hb))
      rw [mulIdentity_3, map_sub, map_mul, map_mul]
      convert this using 1
      noncomm_ring
    | zero => rw [valueEqZero, map_zero, zero_mul, mul_zero, sub_zero]; exact zero_mem _
    | add x y hx hy a a' => rw [addIdentity_2, map_add, add_mul, mul_add, add_sub_add_comm]; exact add_mem (a (e.le hx)) (a' (e.le hy))
    | smul t x hx a => rw [matrixMapSmulEq, idealSpanIdentity_17, smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (a (e.le hx))

variable {g r : ℕ}
def wt : idealMvPowerSeries_2 (g + r) → ℕ := Sum.elim (Fin.addCases (fun _ => 1) fun _ => 0) (Fin.addCases (fun _ => 1) fun _ => 2)
theorem castAddBaseVar (i : idealMvPowerSeries_2 (g + r)) : (∃ i', i = Sum.map (Fin.castAdd r) (Fin.castAdd r) i' ∧ wt i = 1) ∨
    (wt i = 0 ∧ ∀ γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r), OptimalSubvarieties.baseVarInProof γ → ∀ l, γ.1 l i = (1 : SiegelModularVarieties.matrixSymplecticGroup _ ℤ) l i) ∨
      wt i = 2 ∧ ∀ γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r), OptimalSubvarieties.baseVarInProof γ → ∀ l, γ.1 i l = (1 : SiegelModularVarieties.matrixSymplecticGroup _ ℤ) i l := by
  rcases i with i | i <;> induction i using Fin.addCases with
  | left i => first | exact .inl ⟨.inl i, rfl, by simp [wt]⟩ | exact .inl ⟨.inr i, rfl, by simp [wt]⟩
  | right i => first
    | exact .inr (.inl ⟨by simp [wt], fun γ h l => by simpa [OptimalSubvarieties.low, one_apply, Pi.single_apply] using congrFun (h i) l⟩)
    | refine .inr (.inr ⟨by simp [wt], fun γ h l => ?_⟩)
      have := congrArg (OptimalSubvarieties.low ℤ g i ᵥ* ·) (SymplecticGroup.mem_iff'.1 γ.2)
      have e : OptimalSubvarieties.low ℤ g i ᵥ* J (Fin (g + r)) ℤ = -Pi.single (.inr (Fin.natAdd g i)) 1 := by
        ext (k | k) <;> simp [OptimalSubvarieties.low, J, one_apply, Pi.single_apply, eq_comm]
      simp only [← vecMul_vecMul, vecMul_transpose, h i, e, neg_vecMul, neg_inj] at this
      simpa [one_apply, Pi.single_apply, eq_comm] using congrFun this l
theorem fromBlocksIdentity_38 (n : Type) {i l : idealMvPowerSeries_2 (g + r)} (h : wt l ≤ wt i) : ∃ (e : ℤ) (P Q : (idealMvPowerSeries_2 g ⊕ n) ⊕ Unit), (wt l < wt i → e = 0) ∧
    (∀ A : Matrix n n ℚ, fromBlocks (fromBlocks 0 0 0 A) 0 0 0 P Q = 0) ∧ ∀ γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r), OptimalSubvarieties.baseVarInProof γ → ∀ δ,
      γ.1 i l = e * fromBlocks (fromBlocks (OptimalSubvarieties.coeffMembership γ.1) 0 0 δ) 0 0 1 P Q := by
  have k : (∀ γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r), OptimalSubvarieties.baseVarInProof γ → γ.1 i l = (1 : SiegelModularVarieties.matrixSymplecticGroup _ ℤ) i l) → _ := fun k => (⟨(1 : SiegelModularVarieties.matrixSymplecticGroup _ ℤ) i l, .inr (), .inr (),
    fun h => one_apply_ne fun e => h.ne' (congrArg wt e), fun _ => rfl, fun γ a _ => (k γ a).trans (mul_one _).symm⟩ :
    ∃ (e : ℤ) (P Q : (idealMvPowerSeries_2 g ⊕ n) ⊕ Unit), (wt l < wt i → e = 0) ∧ (∀ A : Matrix n n ℚ, fromBlocks (fromBlocks 0 0 0 A) 0 0 0 P Q = 0) ∧
      ∀ γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r), OptimalSubvarieties.baseVarInProof γ → ∀ δ, γ.1 i l = e * fromBlocks (fromBlocks (OptimalSubvarieties.coeffMembership γ.1) 0 0 δ) 0 0 1 P Q)
  rcases castAddBaseVar i with ⟨i, rfl, a⟩ | a | a
  · rcases castAddBaseVar l with ⟨l, rfl, b⟩ | b | b
    exacts [⟨1, .inl (.inl i), .inl (.inl l), by omega, fun _ => rfl, fun _ _ _ => (one_mul _).symm⟩, k (b.2 · · _), by omega]
  · rcases castAddBaseVar l with ⟨l, rfl, b⟩ | b | b
    exacts [by omega, k (b.2 · · _), by omega]
  · exact k (a.2 · · _)

def low {n : Type} (𝔥 : Submodule ℂ (Matrix (idealMvPowerSeries_2 (g + r) ⊕ n) (idealMvPowerSeries_2 (g + r) ⊕ n) ℂ)) (s : ℕ) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {b | ∃ b₁, (∀ i k, wt k + 2 < wt i + s → b₁ i k = 0) ∧ fromBlocks b₁ 0 0 b ∈ 𝔥}
  zero_mem' := ⟨0, fun _ _ _ => rfl, by rw [fromBlocks_zero]; exact zero_mem _⟩
  add_mem' := fun ⟨a, h, m⟩ ⟨b, h', m'⟩ => ⟨a + b, fun i k e => by rw [Matrix.add_apply, h i k e, h' i k e, add_zero],
    by simpa only [fromBlocks_add, add_zero] using add_mem m m'⟩
  smul_mem' := fun t _ ⟨a, h, m⟩ => ⟨t • a, fun i k e => by rw [Matrix.smul_apply, h i k e, smul_zero],
    by simpa only [fromBlocks_smul, smul_zero] using 𝔥.smul_mem t m⟩
theorem eNNRealLeMul (i : idealMvPowerSeries_2 (g + r)) : wt i ≤ 2 := by rcases castAddBaseVar i with ⟨_, -, a⟩ | a | a <;> omega
variable {B : SubmoduleFinAttributeCandData g}
def matrixZModEqEval (b : Fin B.DsImpl.n → SiegelModularVarieties.matrixSymplecticGroup g ℤ) (F : Type) [CommRing F] :
    MatrixMvPolynomialCondition B.E.n F →ₗ[F] Matrix ((idealMvPowerSeries_2 g ⊕ Fin B.D.n) ⊕ Unit) ((idealMvPowerSeries_2 g ⊕ Fin B.D.n) ⊕ Unit) F := Fintype.linearCombination F fun i =>
  (fromBlocks (Sum.elim (fun i => fromBlocks (b i) 0 0 0) (fun i => fromBlocks 0 0 0 (B.D.L.c i)) (B.e.symm i)) 0 0 0).map Int.cast
theorem subgroupZModEqFromBlocks (b : Fin B.DsImpl.n → SiegelModularVarieties.matrixSymplecticGroup g ℤ) (F : Type) [CommRing F] (x x') :
    matrixZModEqEval b F (AdelicGaloisAction.degreeOfEqMinpoly B.e x x') = fromBlocks (fromBlocks (AdelicGaloisAction.arithmeticActionSubring.rangeInclusion F b x) 0 0 (ad B.D.L F x')) 0 0 0 := by
  rw [matrixZModEqEval, Fintype.linearCombination_apply, ← B.e.sum_comp, AdelicGaloisAction.arithmeticActionSubring.rangeInclusionCast, ad]
  ext ((i | i) | i) ((k | k) | k) <;> simp [Matrix.sum_apply, AdelicGaloisAction.ShimuraDatumOperations.inlIdentity_8, AdelicGaloisAction.ShimuraDatumOperations.inrIdentity_3]

theorem fromBlocksMembership (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (j : Jb) {L M : ℕ} (G : AddSubmonoidAevalCondition B r L M) {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (inrIdentitySubmodule G.aMemIntermediateField d e)} {Γ} {𝔥 : Submodule ℂ (MonodromyFramework.matrixSymplecticGroup G.aMemIntermediateField ℂ)} (evalEqFderiv : MvPolynomialSubgroupMemZeroLocusData h S Γ) (cn : IsConnected S) (lie : SubmoduleSubmonoidMatrixCondition_5 𝔥)
    (matrixEqExp : ∀ γ ∈ Γ, NotInPrimeSubalgebraCondition 𝔥 (castMatrixMatrix ℂ γ)) (detEqFromCols : ∀ b ∈ 𝔥, ∃ b₁ b₂, b = fromBlocks b₁ 0 0 b₂) :
    ∃ U : CoeffConstantZeroCondition B.E.n, (∀ p ∈ S, B.E.SubSubmoduleCondition U (B.filterInProof_4 (G.mvPolynomialEqAeval p.2.1)) ∧ ∀ q ∈ S, B.filterInProof_4 (G.mvPolynomialEqAeval q.2.1) ∈ B.E.submoduleSubmodule U (B.filterInProof_4 (G.mvPolynomialEqAeval p.2.1))) ∧
      ∀ k : CoeffConstantZeroCondition B.D.n, B.D.aevalEqPolynomial k = k → (∀ a ∈ k, AdelicGaloisAction.degreeOfEqMinpoly B.e 0 a ∈ U) → ∀ z ∈ submoduleInProof_2 k, fromBlocks 0 0 0 (ad B.D.L ℂ (comapIdentity z)) ∈ 𝔥 := by
  obtain ⟨R, r1, r2, addBound⟩ := fromBlocksEqCardIdentity a x j G
  obtain ⟨b, -, minpolyIdentity⟩ := AdelicGaloisAction.arithmeticActionSubring.rangeInclusionIdentity B.singleIdentity_6
  have nonnegativeStarIdentity : ∀ p ∈ S, p.2.1 ∈ G.aMemIntermediateField.X := fun p hp => (evalEqFderiv.mem p hp).2 1 (one_mem _)
  have eK : ∀ p ∈ S, matrixZModEqEval b ℝ (B.filterInProof_4 (G.mvPolynomialEqAeval p.2.1)) = (2 : ℝ)⁻¹ • R.K p.2.1 := fun p hp => by
    rw [r2, SubmoduleFinAttributeCandData.filterInProof_4, subgroupZModEqFromBlocks, minpolyIdentity.ofRealIdentity (OptimalSubvarieties.rankLeMinpoly (G.mvPolynomialEqAeval p.2.1).1) (nonnegativeStarIdentity p hp).1.2]
    simp only [fromBlocks_smul, smul_zero, inv_smul_smul₀ (two_ne_zero' ℝ)]
  obtain ⟨U, u1, primrecGtUnpair⟩ := sMemEval B.E Γ R.ρ (matrixZModEqEval b ℚ) (matrixZModEqEval b ℝ) (B := (fun p => B.filterInProof_4 (G.mvPolynomialEqAeval p.2.1)) '' S) (fun y y' e => by
      obtain ⟨y₁, y₂, rfl⟩ := AdelicGaloisAction.ShimuraDatumOperations.uIdentity_2 B.e y
      obtain ⟨famZMod_33, y₂', rfl⟩ := AdelicGaloisAction.ShimuraDatumOperations.uIdentity_2 B.e y'
      simp only [subgroupZModEqFromBlocks, fromBlocks_inj] at e
      rw [minpolyIdentity.injectiveRangeInclusion e.1.1, injectiveLieAlgebra B.D.mem e.1.2.2.2]) (fun y y' => by
      obtain ⟨y₁, y₂, rfl⟩ := AdelicGaloisAction.ShimuraDatumOperations.uIdentity_2 B.e y
      obtain ⟨famZMod_33, y₂', rfl⟩ := AdelicGaloisAction.ShimuraDatumOperations.uIdentity_2 B.e y'
      simp only [B.prodIdentity_2.1, AdelicGaloisAction.ShimuraDatumOperations.surjectiveMulVecEq, subgroupZModEqFromBlocks, fromBlocksIdentity_2, minpolyIdentity.colIdentity, mulIdentity_3, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero,
        add_zero, mul_zero])
    (fun f y => by
      have : ∀ (t : ℝ) (n : ℤ), f (t * n) = f t * n := fun t n => by rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
      rw [matrixZModEqEval, matrixZModEqEval, Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => Matrix.ext fun l m => this _ _)
    (by rintro _ ⟨p, hp, rfl⟩; exact (B.prodIdentity_2.2.1 _ _).2 ⟨minpolyIdentity.bij.1 (nonnegativeStarIdentity p hp).1.2, (G.c.bij.1 _ (nonnegativeStarIdentity p hp).2).1⟩)
    (fun γ hγ => Set.forall_mem_image.2 fun p hp => ⟨_, ⟨_, evalEqFderiv.intermediateFieldAlgebraicNumbers γ hγ p hp, rfl⟩, by
      rw [eK _ (evalEqFderiv.intermediateFieldAlgebraicNumbers γ hγ p hp), eK p hp, mul_smul_comm, smul_mul_assoc, ← addBound γ _ (nonnegativeStarIdentity p hp)]
      rfl⟩) (Set.forall_mem_image.2 fun p hp => Set.forall_mem_image.2 fun q hq => by
      obtain ⟨s, t, b1Impl, b2Impl⟩ := MonodromyFramework.keyHconn MonodromyFramework.inlInrSubmoduleMatrix_3 MonodromyFramework.inlInrSubmoduleMatrix_2 (MonodromyFramework.centerInvariant MonodromyFramework.inlInrSubmoduleMatrix_3 MonodromyFramework.submoduleMatrix_74 MonodromyFramework.fillInProof MonodromyFramework.hconnLocSubmoduleMatrix_2 MonodromyFramework.hconnLocSubmoduleMatrix) _ d e h S Γ evalEqFderiv cn _ R p hp q hq
      refine ⟨s, fun i => 2⁻¹ * t i, b1Impl, fun b => ?_⟩
      simp only [eK p hp, eK q hq, ← smul_sub, smul_mul_assoc, mul_smul_comm, b2Impl, Finset.smul_sum, smul_smul])
  refine ⟨U, fun p hp => ⟨(u1 _ ⟨p, hp, rfl⟩).1, fun q hq => (u1 _ ⟨p, hp, rfl⟩).2 ⟨q, hq, rfl⟩⟩, fun k pf hk => ?_⟩
  have step : ∀ y ∈ k, ∀ s b₁ b₂, (∀ i k, wt k + 2 < wt i + s → b₁ i k = 0) →
      (∀ a ∈ 𝔥, a * fromBlocks b₁ 0 0 b₂ - fromBlocks b₁ 0 0 b₂ * a ∈ 𝔥) →
      idealSpan_2 ℂ (ad B.D.L ℚ y) * b₂ - b₂ * idealSpan_2 ℂ (ad B.D.L ℚ y) ∈ low 𝔥 (s + 1) := fun y hy s b₁ b₂ lo finrankEqProd => by
    obtain ⟨n, c, γ, g1, g2⟩ := primrecGtUnpair _ (hk y hy)
    simp only [subgroupZModEqFromBlocks, map_zero, r1] at g2
    refine ⟨∑ t, c t • (SiegelModularVarieties.SequenceOfBlowupsCondition.castMatrix ℂ (γ t).1.1 * b₁ * SiegelModularVarieties.SequenceOfBlowupsCondition.castMatrix ℂ (γ t)⁻¹.1.1 - b₁), fun i k e => ?_, ?_⟩
    · rw [sumEqMatrix_8]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
      have n1 := mt (lo l m) n0
      have o : (1 : SiegelModularVarieties.matrixSymplecticGroup (g + r) ℂ) = SiegelModularVarieties.SequenceOfBlowupsCondition.castMatrix ℂ (1 : MonodromyFramework.submoduleAddSubmonoid G.aMemIntermediateField).1.1 := (Matrix.map_one _ Int.cast_zero Int.cast_one).symm
      have P : ∀ δ : MonodromyFramework.submoduleAddSubmonoid G.aMemIntermediateField, OptimalSubvarieties.baseVarInProof δ.1.1 := fun δ => OptimalSubvarieties.baseVarInProof_2 a.l δ.1.2
      simp only [o, SiegelModularVarieties.SequenceOfBlowupsCondition.castMatrix, map_apply]
      by_cases c1 : wt l < wt i
      · obtain ⟨e, _, _, d1, -, d2⟩ := fromBlocksIdentity_38 Unit c1.le
        simp only [d2 _ (P _) 0, d1 c1, zero_mul, Int.cast_zero, sub_zero, mul_zero, Finset.sum_const_zero]
      by_cases c2 : wt k < wt m
      · obtain ⟨e, _, _, d1, -, d2⟩ := fromBlocksIdentity_38 Unit c2.le
        simp only [d2 _ (P _) 0, d1 c2, zero_mul, Int.cast_zero, sub_zero, mul_zero, Finset.sum_const_zero]
      obtain ⟨e₁, P₁, Q₁, -, d1, d2⟩ := fromBlocksIdentity_38 (Fin B.D.n) (show wt l ≤ wt i by omega)
      obtain ⟨e₂, P₂, Q₂, -, d3, mulLePow⟩ := fromBlocksIdentity_38 (Fin B.D.n) (show wt k ≤ wt m by omega)
      have := congrArg ((e₁ * e₂ : ℂ) * ·) (g2 P₁ Q₁ P₂ Q₂)
      simp only [d1, d3, Rat.cast_zero, zero_mul, mul_zero, sub_zero, Finset.mul_sum] at this
      refine (Finset.sum_congr rfl fun t _ => ?_).trans this
      rw [d2 _ (P _) (γ t).2.1.1, mulLePow _ (P _) (γ t)⁻¹.2.1.1, d2 _ (P 1) (1 : MonodromyFramework.submoduleAddSubmonoid G.aMemIntermediateField).2.1.1, mulLePow _ (P 1) (1 : MonodromyFramework.submoduleAddSubmonoid G.aMemIntermediateField).2.1.1]
      simp only [Int.cast_mul]
      ring
    · have : idealSpan_2 ℂ (ad B.D.L ℚ y) * b₂ - b₂ * idealSpan_2 ℂ (ad B.D.L ℚ y) = ∑ t, c t • (idealIdentity ℂ (γ t).2.1 * b₂ * idealIdentity ℂ (γ t)⁻¹.2.1 - b₂) := by
        ext i k
        rw [sumEqMatrix_8, ← mul_one (_ * b₂), ← one_mul (b₂ * _), ← mul_assoc 1, Matrix.sub_apply, mulEqSum_21, mulEqSum_21, ← idealIdentityEqOne]
        simp only [← Finset.sum_sub_distrib, ← mul_sub]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => congrArg _
          (g2 (.inl (.inr i)) (.inl (.inr l)) (.inl (.inr m)) (.inl (.inr k))).symm
      convert sum_mem fun t (_ : t ∈ Finset.univ) => 𝔥.smul_mem (c t) (matrixEqExp _ (g1 t) 𝔥 _ lie finrankEqProd)
      have s : ∀ δ : MonodromyFramework.submoduleAddSubmonoid G.aMemIntermediateField, castMatrixMatrix ℂ δ (fromBlocks b₁ 0 0 b₂) = fromBlocks (SiegelModularVarieties.SequenceOfBlowupsCondition.castMatrix ℂ δ.1.1 * b₁ * SiegelModularVarieties.SequenceOfBlowupsCondition.castMatrix ℂ δ⁻¹.1.1) 0 0
          (idealIdentity ℂ δ.2.1 * b₂ * idealIdentity ℂ δ⁻¹.2.1) := fun δ => by
        rw [castMatrixMatrix, castMatrixFromBlocks, castMatrixFromBlocks, fromBlocksIdentity_2, fromBlocksIdentity_2, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, ← Int.cast_mul, ← Units.val_mul,
          ← map_mul, ← Prod.fst_mul, inv_mul_cancel, Prod.fst_one, map_one, Units.val_one, Int.cast_one, one_smul]
      simp only [this, s]
      ext (i | i) (k | k) <;> simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, sub_self, smul_zero, Finset.sum_const_zero]
  have out : ∀ b ∈ low 𝔥 5, fromBlocks 0 0 0 b ∈ 𝔥 := fun b ⟨b₁, h1, h2⟩ =>
    (Matrix.ext fun i k => h1 i k (by have := eNNRealLeMul k; omega) : b₁ = 0) ▸ h2
  have a2 : ∀ y ∈ B.D.aevalEqPolynomial k, idealSpan_2 ℂ (ad B.D.L ℚ y) ∈ low 𝔥 5 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, hy, y', hy', rfl⟩ := hy
      rw [mulIdentity_3, map_sub, map_mul, map_mul]
      refine step y hy 4 0 _ (fun _ _ _ => rfl) fun t ht => ?_
      obtain ⟨t₁, t₂, rfl⟩ := detEqFromCols t ht
      have := out _ (neg_mem (differentialEqAevalAeval pf (low 𝔥) (fun y hy s b ⟨b₁, h1, h2⟩ => step y hy s b₁ b h1 fun t ht => lie t ht _ h2) 4 y' hy' 0 t₂
        ⟨t₁, fun i k e => by have := eNNRealLeMul i; omega, ht⟩))
      rwa [fromBlocksIdentity_2, fromBlocksIdentity_2, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, mul_zero, zero_mul, add_neg_cancel, add_neg_cancel,
        add_neg_cancel, ← sub_eq_add_neg, ← neg_sub]
    | zero => rw [valueEqZero, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [addIdentity_2, map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [matrixMapSmulEq, idealSpanIdentity_17]; exact Submodule.smul_mem _ _ ha
  refine fun z hz => out _ ?_
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, hy, rfl⟩ := hy
    rw [show comapIdentity (isAdicCompleteIdeal y) = fun i => (y i : ℂ) from funext fun _ => Complex.ofReal_ratCast _, ← idealSpanIdentity_16]
    exact a2 y (pf.ge hy)
  | zero => rw [show comapIdentity (0 : MatrixMvPolynomialCondition B.D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, valueEqZero]; exact zero_mem _
  | add a b _ _ ha hb => rw [show comapIdentity (a + b) = comapIdentity a + comapIdentity b from funext fun _ => Complex.ofReal_add _ _, addIdentity_2]; exact add_mem ha hb
  | smul t a _ ha =>
    rw [show comapIdentity (t • a) = (t : ℂ) • comapIdentity a from funext fun _ => Complex.ofReal_mul _ _, matrixMapSmulEq]; exact Submodule.smul_mem _ _ ha
end MixedShimura.A
