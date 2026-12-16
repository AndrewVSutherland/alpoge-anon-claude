import P.InvariantKernelsAndNorms.FixedLocusForms.GBij
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.SignIsIntegralOne
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.ModCastBetaReduceTheory
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.AutomorphicForms.P PureShimura.FixedLocusForms.Bc SiegelModularVarieties.IntegralClosureBounds MvPolynomial
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut idealEqLog subgroupInProof_4 existsFderivContDiff Int AlgebraicIndependentIntermediate CardCondition PowLePowRightOneLeTwoCondition)
open AutomorphicForms (adjoinEqA cardEqT BasisAevalIdentityCondition)
open W.ConsInjectiveIffLinearIndependentTheory (hzkImpl)

theorem finrankNeMul {O 𝓕 V : Type} [CommRing O] [IsDomain O] [Algebra ℂ O] [CommRing 𝓕] [Algebra ℂ 𝓕] [AddCommGroup V] [Module ℂ V]
    {E : ℕ → Submodule ℂ O} (o : 1 ∈ E 0) (mul : ∀ {a b x y}, x ∈ E a → y ∈ E b → x * y ∈ E (a + b)) (ρ : O →ₐ[ℂ] 𝓕) (Φ : V →ₗ[ℂ] 𝓕)
    {k Q : ℕ} [Module.Finite ℂ (E k)] (subringEqOne : ∀ j ≤ 3 * Q + k, ∀ g ∈ E j, ρ g = 0 → g = 0) {S : Set V}
    (existsCastSubmatrix : ∀ x ∈ Submodule.span ℂ S, ∃ u ∈ E k, ∃ w ≤ Q, ∃ v ∈ E w, v ≠ 0 ∧ ρ v * (ρ u - Φ x) = 0)
    (injectiveIdentity : ∀ u ∈ E k, ∃ x ∈ Submodule.span ℂ S, Φ x = ρ u) : ∃ b : Module.Basis (Fin (Module.finrank ℂ (E k))) ℂ (E k),
      ∃ w ≤ Module.finrank ℂ (E k) * Q, ∃ v ∈ E w, v ≠ 0 ∧ ∀ i, ∃ x ∈ S, ρ v * (ρ (b i) - Φ x) = 0 := by
  let G := fun x (u : E k) => ∃ w ≤ Q, ∃ v ∈ E w, v ≠ 0 ∧ ρ v * (ρ u - Φ x) = 0
  have a : ∀ x ∈ Submodule.span ℂ S, ∃ u ∈ Submodule.span ℂ {u | ∃ x ∈ S, G x u}, G x u := fun x h => by
    induction h using Submodule.span_induction with
    | mem x m =>
      obtain ⟨u, p, q⟩ := existsCastSubmatrix x (Submodule.subset_span m)
      exact ⟨⟨u, p⟩, Submodule.subset_span ⟨x, m, q⟩, q⟩
    | zero => exact ⟨0, zero_mem _, 0, Q.zero_le, 1, o, one_ne_zero, by simp⟩
    | smul c x _ p =>
      obtain ⟨u, p, w, l, v, m, n, e⟩ := p
      exact ⟨c • u, Submodule.smul_mem _ _ p, w, l, v, m, n, by
        rw [SetLike.val_smul, map_smul, map_smul, ← smul_sub, mul_smul_comm, e, smul_zero]⟩
    | add x y s t p q =>
      obtain ⟨⟨u, p, w, l, v, m, n, e⟩, u', p', w', l', v', m', n', e'⟩ := p, q
      obtain ⟨u₃, p₃, w₃, l₃, v₃, m₃, n₃, e₃⟩ := existsCastSubmatrix _ (add_mem s t)
      obtain rfl := sub_eq_zero.1 ((mul_eq_zero.1 (subringEqOne _ (by omega) _ (mul (mul (mul m m') m₃) (sub_mem p₃ (u + u').2)) (by
        simp only [map_mul, map_sub, map_add, AddMemClass.coe_add] at e₃ ⊢
        linear_combination ρ v * ρ v' * e₃ - ρ v' * ρ v₃ * e - ρ v * ρ v₃ * e'))).resolve_left (mul_ne_zero (mul_ne_zero n n') n₃))
      exact ⟨u + u', add_mem p p', w₃, l₃, v₃, m₃, n₃, e₃⟩
  have t : ⊤ ≤ Submodule.span ℂ {u | ∃ x ∈ S, G x u} := fun u _ => by
    obtain ⟨x, m, e⟩ := injectiveIdentity u u.2
    obtain ⟨u', p, w, l, v, q, n, e'⟩ := a x m
    rwa [← show u' = u from Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 (subringEqOne _ (by omega) _ (mul q (sub_mem u'.2 u.2)) (by
      rwa [map_mul, map_sub, ← e]))).resolve_left n))]
  let b := (Module.Basis.ofSpan t).reindex ((Module.Basis.ofSpan t).indexEquiv (Module.finBasis ℂ (E k)))
  choose x x1 w l v m n e using fun i => Module.Basis.ofSpan_subset t ⟨_, (Module.Basis.reindex_apply _ _ i).symm.trans (rfl : _ = b i)⟩
  refine ⟨b, ∑ i, w i, (Finset.sum_le_card_nsmul _ _ Q fun i _ => l i).trans_eq (by simp), ∏ i, v i, ?_,
    Finset.prod_ne_zero_iff.2 fun i _ => n i, fun i => ⟨x i, x1 i, ?_⟩⟩
  · exact Finset.cons_induction (motive := fun s => ∏ i ∈ s, v i ∈ E (∑ i ∈ s, w i)) o
      (fun i s _ h => by rw [Finset.prod_cons, Finset.sum_cons]; exact mul (m i) h) _
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_assoc, e, mul_zero]
theorem cardInProof_24 {ι : Type} [Fintype ι] {B : ℝ} {f : ι → ℂ} (h : ∀ i, PowLePowRightOneLeTwoCondition B (f i)) : PowLePowRightOneLeTwoCondition (Fintype.card ι + B) (∑ i, f i) := by
  simpa using PureShimura.W.ConsInjectiveIffLinearIndependentTheory.natDegreeNeEval Finset.univ 1 f (fun i _ => h i) (B' := Fintype.card ι) (by
    simpa using (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
theorem subEqAddNegCard {B : ℝ} {x y : ℂ} (a : PowLePowRightOneLeTwoCondition B x) (b : PowLePowRightOneLeTwoCondition B y) : PowLePowRightOneLeTwoCondition (2 + B) (x - y) := by
  simpa [sub_eq_add_neg] using cardInProof_24 (f := ![x, -y]) fun i => by
    fin_cases i; exacts [a, by simpa using PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mulEqSubmonoid b 1]
variable {D : Dt} {Γ : Subgroup (memPts D.n)} {γ : memPts D.n} {l : FlipCondition D.n ℚ} {k : ℕ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ}
theorem arithmeticActionGt_2 (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (h : γ ∈ D.subMembership 3) (m : distLeAdd D (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹) f) : distLeAdd D l fun y => f (arithmeticAction γ y) := by
  obtain ⟨a, C, j, b⟩ := m
  obtain ⟨K, K0, q⟩ := (LinearMap.toContinuousLinearMap (γ.1.map (Int.cast : ℤ → ℝ)).mulVecLin).bound
  refine ⟨(pullIff c).2 ((((pullIff c).1 a).comp (c.differentiableAtGtTop γ (subgroupEquiv_2 h)).differentiableOn fun v x =>
    (c.bij.2 _ (arithmeticActionMembership (subgroupEquiv_2 h) (c.bij.1 v x).1)).1).congr fun v x =>
      congrArg f (c.bij.2 _ (arithmeticActionMembership (subgroupEquiv_2 h) (c.bij.1 v x).1)).2.1.symm), |C| * (1 + K) ^ j, j, fun y x => (b _ (arithmeticActionMemMatrix h x)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by
    nlinarith [norm_nonneg y, show ‖arithmeticAction γ y‖ ≤ K * ‖y‖ from q y]) j) (by positivity) (abs_nonneg C)
theorem sumFnUnivGt {m : ℕ} {φ : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ} (h : ∀ j, mvPowerSeries_2 D Γ l k (φ · j)) (x : Fin m → ℂ) : mvPowerSeries_2 D Γ l k fun y => x ⬝ᵥ φ y :=
  ⟨Finset.sum_fn Finset.univ (fun j => x j • fun y => φ y j) ▸ Finset.sum_induction _ (distLeAdd D l) (fun _ _ => unfoldNormBound_3) unfoldMap
    fun j _ => unfoldNormBound_2 (h j).1 _, fun γ g e y a => by
      beta_reduce
      rw [show φ (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k • φ y from funext fun j => (h j).2 γ g e y a, dotProduct_smul]; rfl⟩
theorem castGtIdentity (cn : BasisAevalIdentityCondition) (δ : memPts D.n) (h : γ ∈ D.subMembership 3) (m : y ∈ D.X) :
    D.castGt (adjoinEqA D (δ * γ)) y = D.castGt (adjoinEqA D δ) (arithmeticAction γ y) * D.castGt (adjoinEqA D γ) y := by rw [mulIdentity_14, (valuationSubringValuation cn (subgroupEquiv_2 h) m).2.1]

theorem factorialBound_4 (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (addBound_3 : F.LieSubmoduleCondition) (rangeLeStar : NumberFieldSubmoduleCondition) (detMatrix : LieCardCondition) (subringEqOne : EvalExpCondition) (existsCastSubmatrix : LocMeasureCondition_3) : NumberFieldGeneralPositionCondition := fun η hValuePos_3 D₀ y₀ t₀ C n => by
  classical
  obtain ⟨⟨c₀, _, -, h0⟩, c₂, h2⟩ := rangeLeStar D₀ y₀ t₀ C n, detMatrix D₀ C.existsMvPolynomialIdeal.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, c₁, _, -, h1⟩ := subringEqOne D₀ y₀ t₀ C n, existsCastSubmatrix η hValuePos_3 D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : PbImpl fun W => (W + 3 * W ^ c₁) ^ c₃ + W ^ c₂ * W * W ^ n * W ^ c₁ := by pb
  obtain ⟨a₂, p2⟩ : PbImpl fun W => 2 * (2 * W) ^ c₀ * W := by pb
  obtain ⟨a₃, p3Impl⟩ : PbImpl fun W => W ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W) := by pb
  beta_reduce at p1 p2 p3Impl
  refine ⟨a₁ + c₁ + a₃ + 1, (), trivial, fun D ι X t s hn b E Γ Y B k β F L hB hValuePos_27 hF => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have S2Impl : 2 ≤ S := by omega
  have q0 : ∀ c ≤ a₁ + c₁ + a₃ + 1, S ^ c ≤ B := fun c v => (Nat.pow_le_pow_right (by omega) v).trans hB
  have MatrixEncardCondition : S ≤ B := by simpa using q0 1 (by omega)
  have q1Impl := (p1 S S2Impl).trans (Nat.pow_le_pow_right (by omega) (show a₁ ≤ a₁ + c₁ + a₃ + 1 by omega))
  obtain ⟨c, -⟩ := addBound_2 D
  haveI := mvPolynomialEqAdjoin (vanishingIdealEqIdeal addBound_3 D)
  obtain ⟨𝓛, l1, o⟩ := h0 D ι X t s hn b E Γ Y B L
  generalize hT : B ^ (a₁ + c₁ + a₃ + 1) = T at hF
  have T1 : B ^ c₁ ≤ T := hT ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have T2Impl : B ≤ T := hT ▸ Nat.le_self_pow (by omega) B
  choose m φ m1 prodEqMul using fun i l => show ∃ (m : ℕ) (φ : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ), m ≤ β ∧ (KInProof D B (t i) l → _) from
    (em (KInProof D B (t i) l)).elim (fun h => (hF.2 i l h).imp fun _ a => a.imp fun _ a => ⟨a.1, fun _ => a.2⟩)
      fun h => ⟨0, 0, by simpa using hValuePos_27, fun a => (h a).elim⟩
  let R := fun l => Classical.epsilon fun l' => l' ∈ 𝓛 ∧ ∃ γ ∈ Γ, isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹ = l'
  have cjImpl : ∀ (γ δ : memPts D.n) l, isAlgebraicIff γ * (isAlgebraicIff δ * l * isAlgebraicIff δ⁻¹) * isAlgebraicIff γ⁻¹ = isAlgebraicIff (γ * δ) * l * isAlgebraicIff (γ * δ)⁻¹ := fun γ δ l => by
    simp only [_root_.mul_inv_rev, mulIdentity_7, mul_assoc]
  have R1Impl : ∀ l, ∀ δ ∈ Γ, R (isAlgebraicIff δ * l * isAlgebraicIff δ⁻¹) = R l := fun l δ d => congrArg Classical.epsilon (_root_.funext fun l' => propext (and_congr_right'
    ⟨fun ⟨γ, g, e⟩ => ⟨_, mul_mem g d, cjImpl γ δ l ▸ e⟩, fun ⟨γ, g, e⟩ => ⟨_, mul_mem g (inv_mem d), by rwa [cjImpl, inv_mul_cancel_right]⟩⟩))
  choose! R2Impl g g1 g2 using fun i l (h : KInProof D B (t i) l) => show R l ∈ 𝓛 ∧ ∃ γ ∈ Γ, isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹ = R l from
    Classical.epsilon_spec (p := fun l' => l' ∈ 𝓛 ∧ ∃ γ ∈ Γ, isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹ = l') ((o i l h).2.1.elim fun γ a => ⟨_, a.2, γ, a.1, rfl⟩)
  have SubmoduleEvalCondition : ∀ i l, KInProof D B (t i) l → KInProof D B (t i) (R l) := fun i l h => g2 i l h ▸ (o i l h).2.2 _ (g1 i l h)
  have MatrixMvPolynomialCondition_3 : ∀ i l, KInProof D B (t i) l → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), arithmeticAction (g i l) y ∈ subgroupRingAut D (matrixInProof_6 (R l)) := fun i l h y x =>
    g2 i l h ▸ arithmeticActionMemMatrix (L.1 (g1 i l h)) x
  let κ := Σ p : Fin 2 × 𝓛, Fin (m p.1 p.2)
  let J := fun i l y => D.castGt (adjoinEqA D (g i l)⁻¹) (arithmeticAction (g i l) y) ^ k
  have LamAlgebraicNumbersCondition : ∀ i l, KInProof D B (t i) l → ∀ y ∈ D.X, J i l y * D.castGt (adjoinEqA D (g i l)) y ^ k = 1 := fun i l h y x => by
    rw [← mul_pow, ← castGtIdentity cn _ (L.1 (g1 i l h)) x, inv_mul_cancel, show adjoinEqA D 1 = 1 from idealIdentityEqOne, castGtEqOne cn x, one_pow]
  let a := fun i l y (q : κ) => if q.1.1 = i ∧ q.1.2 = R l then φ _ _ (arithmeticAction (g i l) y) q.2 * J i l y else 0
  have axImpl : ∀ (x : κ → ℂ) i l h y (p : 𝓛), p = R l → a i l y ⬝ᵥ x = (fun j => x ⟨(i, p), j⟩) ⬝ᵥ φ i p (arithmeticAction (g i l) y) * J i l y :=
    fun x i l (h : KInProof D B (t i) l) y p e => by
      rw [dotProduct, Fintype.sum_sigma, Finset.sum_eq_single (i, p) (fun q _ n => Finset.sum_eq_zero fun j _ => by
        simp only [a]; rw [if_neg fun z => n (Prod.ext z.1 (Subtype.ext (z.2.trans e.symm))), zero_mul]) (by simp), dotProduct,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [a]; rw [if_pos ⟨trivial, e⟩]; ring
  have smImpl : ∀ i l y, KInProof D B (t i) l → aevalIff_2 l y = y → submoduleAddSubmonoid D T y → ∃ σ : ℂ, σ ≠ 0 ∧ PowLePowRightOneLeTwoCondition (β + β) (σ * F i l y) ∧
      ∀ q, PowLePowRightOneLeTwoCondition (β + β) (σ * a i l y q) := fun i l y h e x => by
    obtain ⟨n, ⟨-, σ, s0, s1⟩, -⟩ := (prodEqMul i _ (SubmoduleEvalCondition i l h)).2 _ (MatrixMvPolynomialCondition_3 i l h y ⟨x.1.1, e⟩).2 (arithmeticActionInProof (L.1 (g1 i l h)) x)
    obtain ⟨-, τ, t0, t1⟩ := ((prodEqMul i l h).2 y e x).2.2 _ (g1 i l h)
    have j := LamAlgebraicNumbersCondition i l h y x.1.1
    rw [g2 i l h] at t1
    refine ⟨_, mul_ne_zero (mul_ne_zero (mul_ne_zero s0 t0) n) (right_ne_zero_of_mul_eq_one j), ?_, ?_⟩
    · convert PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mul (s1 none) (t1 1) using 1
      simp only [Option.elim, Matrix.cons_val]; ring
    rintro ⟨⟨i', l', v⟩, q⟩
    simp only [a]
    split_ifs with z
    · obtain ⟨rfl, rfl⟩ := z
      convert PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mul (s1 (some q)) (t1 0) using 1
      simp only [Option.elim, Matrix.cons_val]
      linear_combination σ * τ * F i' (R l) (arithmeticAction (g i' l) y) * φ i' (R l) (arithmeticAction (g i' l) y) q * j
    · rw [mul_zero]; exact PureShimura.W.ConsInjectiveIffLinearIndependentTheory.aevalIff
  choose σ s0 s1 using fun p : {p : (Fin 2 → FlipCondition D.n ℚ) × MatrixMvPolynomialCondition D.n ℝ // (∀ i, KInProof D B (t i) (p.1 i)) ∧ AevalIffSubgroupCondition D (aevalIff_2 ι y₀) t η T p.1 p.2} =>
    show ∃ σ : ℂ, σ ≠ 0 ∧ ∀ q, PowLePowRightOneLeTwoCondition (2 + 5 * β) ((σ • (a 0 (p.1.1 0) p.1.2 - a 1 (p.1.1 1) p.1.2)) q) by
      obtain ⟨⟨l, x⟩, u, v⟩ := p
      choose σ s0 s1 s2 using fun i => smImpl i (l i) x (u i) (v.2.1 i) v.1
      obtain ⟨-, τ, t0, t1⟩ := hF.1 l x u v
      have n := fun i => mul_ne_zero (s0 i) ((prodEqMul i _ (u i)).2 x (v.2.1 i) v.1).1
      refine ⟨_, mul_ne_zero (mul_ne_zero (n 0) (n 1)) t0, fun q => ?_⟩
      convert subEqAddNegCard (PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mul (PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mul (s2 0 q) (s1 1)) (t1 0)) (PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mul (PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mul (s2 1 q) (s1 0)) (t1 1)) using 1
      · ring
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hz := hzkImpl _ κ _ _ (Fintype.card κ) (by positivity) s1 ((Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℂ))
  obtain ⟨_, d⟩ := finrankLeN L.1 fun j f => h2 D ι X Γ Y k j f s hn b L
  have key := fun existsCastSubmatrix => finrankNeMul (E := EEImpl D Γ) (fun _ _ _ _ _ => by simp) mulMemAdd_6 (toPArithmeticAction D t B)
    (of fun p : matrixInProof_25 D t B => a p.1.1 p.1.2.1 p.1.2.2).mulVecLin (k := k) (Q := S ^ c₁) (fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := gIdentity_5 L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L ((Nat.pow_le_pow_left (by omega) _).trans
        ((Nat.le_add_right _ _).trans (q1Impl.trans hB))) a (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2))
    existsCastSubmatrix fun u hu => by
      obtain ⟨u, u1, rfl⟩ := gIdentity_5 L.1 hu
      choose! x hx using fun (p : Fin 2 × 𝓛) h => (prodEqMul p.1 p.2 h).1.2 u ⟨unfoldMatrixIff u1.1 _, fun γ g _ y m => arithmeticActionEqCastGt u1 g m.1⟩
      have e : ∀ i l, KInProof D B (t i) l → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), a i l y ⬝ᵥ (fun q => x q.1 q.2) = u y := fun i l h y m => by
        rw [axImpl _ i l h y ⟨_, R2Impl i l h⟩ rfl, ← hx (i, ⟨_, R2Impl i l h⟩) (SubmoduleEvalCondition i l h) _ (MatrixMvPolynomialCondition_3 i l h y m), arithmeticActionEqCastGt u1 (g1 i l h) m.1]
        linear_combination u y * LamAlgebraicNumbersCondition i l h y m.1
      exact ⟨_, hz _ fun p => by rw [smul_dotProduct, sub_dotProduct, e _ _ (p.2.1 0) _ ⟨p.2.2.1.1.1, p.2.2.2.1 0⟩,
        e _ _ (p.2.1 1) _ ⟨p.2.2.1.1.1, p.2.2.2.1 1⟩, sub_self, smul_zero], funext fun p => e _ _ p.2.1 _ p.2.2⟩
  refine (key fun x hx => ?_).elim fun bs ⟨w, w1Impl, v, v1, v2, v3⟩ => ?_
  swap
  · obtain ⟨z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := spanIdentity_55 L.1 bs
    obtain ⟨v, gLePow, rfl⟩ := gIdentity_5 L.1 v1
    refine ⟨_, z, w, v, z2Impl, z1Impl, w1Impl.trans ((Nat.mul_le_mul_right _ (d.trans (Nat.mul_le_mul (by gcongr <;> omega)
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (finrankDivLeSelfLe.trans hn)))))).trans
        ((Nat.le_add_left _ _).trans q1Impl)), ⟨gLePow, by_contra fun z => v2 (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩))⟩,
      fun l y h e x v0 => ?_⟩
    obtain ⟨τ, t0, t1, t2⟩ := smImpl 0 l y h e (impGcongrSubset x T2Impl)
    obtain ⟨W, hW⟩ : ∃ W, W = B + ⌊β⌋₊ + 2 := ⟨_, rfl⟩
    have b1Impl : β ≤ W := by rw [hW]; push_cast; linarith [Nat.lt_floor_add_one β, B.cast_nonneg (α := ℝ)]
    have b2Impl : Fintype.card κ ≤ W ^ a₂ := le_trans (by
      rw [Fintype.card_sigma]
      refine (Finset.sum_le_card_nsmul _ _ W fun p _ => by rw [Fintype.card_fin]; exact mod_cast (m1 _ _).trans b1Impl).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, smul_eq_mul]
      gcongr
      exact l1.trans (Nat.pow_le_pow_left (by omega) _)) (p2 W (by omega))
    have b3Impl : Fintype.card κ + (Fintype.card κ * (2 + 5 * β + Fintype.card κ) + (β + β)) ≤ (B + β + 2) ^ (a₁ + c₁ + a₃ + 1) := by
      have hZModIdentity_8 : (Fintype.card κ : ℝ) ≤ W ^ a₂ := by exact mod_cast b2Impl
      have b4Impl : ((W : ℝ) ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W)) ≤ W ^ (a₁ + c₁ + a₃ + 1) := by
        exact mod_cast (p3Impl W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))
      refine le_trans (by rw [← two_mul]; gcongr) (b4Impl.trans (pow_le_pow_left₀ W.cast_nonneg ?_ _))
      rw [hW]; push_cast; linarith [Nat.floor_le hValuePos_27]
    refine ⟨fun z => ((prodEqMul 0 l h).2 y e (impGcongrSubset x T2Impl)).1 (congrFun z none), τ, t0, fun o => PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mono ?_ b3Impl⟩
    rcases o with _ | i
    · exact PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mono t1 (by rw [← add_assoc]; exact le_add_of_nonneg_left (by positivity))
    obtain ⟨u, u1, primrecGtUnpair⟩ := v3 i
    have := sub_eq_zero.1 ((mul_eq_zero.1 (congrFun primrecGtUnpair ⟨(0, l, y), h, x.1.1, e⟩)).resolve_left v0)
    convert cardInProof_24 fun q => PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mul (u1.2 q) (t2 q) using 1
    change τ * z y i = _
    rw [(powMemAddSubmonoid i ⟨y, x.1.1⟩).trans this]
    exact (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun q _ => by simp only [of_apply]; ring)
  clear key hz s1 smImpl h0 h2 h3 p1 p2 p3Impl q1Impl hF rangeLeStar detMatrix subringEqOne existsCastSubmatrix addBound_3 addBound_2 l1 d hT T2Impl m1 hB
  refine (h1 D ι X t s hn b E Γ Y B L k (fun i l y => a i l y ⬝ᵥ x) (hS ▸ q0 _ (by omega))
    (unfoldInProof_4 ⟨fun i l h y m => ⟨?_, fun δ d => ?_⟩, fun l y u v => ?_⟩ T1)).elim
    fun u ⟨w, v, u1, w1Impl, ⟨v1, y, y1Impl, y2⟩, primrecGtUnpair⟩ => ⟨mk u1, adjoinRootMembership u1, w, hS ▸ w1Impl, mk v1, adjoinRootMembership v1, fun z => y2 (congrArg (evalIdentity_24 ⟨y, y1Impl⟩) z), funext fun p =>
      mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => sub_eq_zero.2 (primrecGtUnpair _ _ p.2.1 _ p.2.2 n))⟩
  · beta_reduce
    rw [funext fun y => axImpl x i l h y ⟨_, R2Impl i l h⟩ rfl]
    obtain ⟨j1Impl, C, j, j2Impl⟩ := (subalgebraInProof_6 D).pow_mem (castGtMembership cn (adjoinEqA D (g i l)⁻¹)) k
    exact arithmeticActionGt_2 c (L.1 (g1 i l h)) ((congrArg (InvariantKernel.distLeAdd D · _) (g2 i l h)).mpr (unfoldNormBound (sumFnUnivGt (prodEqMul i _ (SubmoduleEvalCondition i l h)).1.1 _).1
      ⟨j1Impl, C, j, fun y m => j2Impl y m.1⟩))
  · have h' := (o i l h).2.2 δ d
    have e := (sumFnUnivGt (prodEqMul i _ (SubmoduleEvalCondition i l h)).1.1 fun j => x ⟨(i, ⟨_, R2Impl i l h⟩), j⟩).2 _ (mul_mem (mul_mem (g1 i _ h') d)
      (inv_mem (g1 i l h))) (by
        have := cjImpl (g i (isAlgebraicIff δ * l * isAlgebraicIff δ⁻¹) * δ * (g i l)⁻¹) (g i l) l
        rw [inv_mul_cancel_right, ← cjImpl _ δ, g2 i _ h', g2 i l h, R1Impl l δ d] at this
        generalize g i _ * δ * (g i l)⁻¹ = ε at this ⊢
        rw [← congrArg (· * isAlgebraicIff ε) this, mul_assoc _ (isAlgebraicIff ε⁻¹), (invEqRightInvSubMembershipEq ε).2, mul_one]) _ (MatrixMvPolynomialCondition_3 i l h y m)
    have j1Impl := castGtIdentity cn (g i (isAlgebraicIff δ * l * isAlgebraicIff δ⁻¹) * δ * (g i l)⁻¹) (L.1 (g1 i l h)) m.1
    rw [inv_mul_cancel_right, castGtIdentity cn _ (L.1 d) m.1] at j1Impl
    have j2Impl := congrArg (· ^ k) j1Impl
    simp only [mul_pow, ← AutomorphicForms.P.arithmeticActionIdentity, inv_mul_cancel_right] at j2Impl e
    beta_reduce
    rw [axImpl x i l h y ⟨_, R2Impl i l h⟩ rfl, axImpl x i _ h' _ ⟨_, R2Impl i l h⟩ (R1Impl l δ d).symm, ← AutomorphicForms.P.arithmeticActionIdentity, e]
    have hValuationSubringGtPowerSeries := LamAlgebraicNumbersCondition i l h y m.1
    have hPowerSeriesGt := LamAlgebraicNumbersCondition i _ h' _ (arithmeticActionMembership (subgroupEquiv_2 (L.1 d)) m.1)
    generalize J i l y = A, J i _ (arithmeticAction δ y) = A', _ ⬝ᵥ φ i _ (arithmeticAction (g i l) y) = G at hValuationSubringGtPowerSeries hPowerSeriesGt ⊢
    linear_combination G * (D.castGt (adjoinEqA D δ) y ^ k * A * hPowerSeriesGt - A * A' * j2Impl -
      D.castGt (adjoinEqA D (g i (isAlgebraicIff δ * l * isAlgebraicIff δ⁻¹) * δ * (g i l)⁻¹)) (arithmeticAction (g i l) y) ^ k * A' * hValuationSubringGtPowerSeries)
  · have := (Submodule.span_le (p := LinearMap.ker (dotProductBilin ℂ ℂ _))).2 (fun _ h => h.1 ⟨(l, y), u, v⟩) hx
    rw [LinearMap.mem_ker, dotProductBilin_apply_apply, smul_dotProduct, sub_dotProduct] at this
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (s0 _))
end PureShimura.FixedLocusForms.ModCastBetaReduceTheory
