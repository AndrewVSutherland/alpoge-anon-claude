import P.PureShimuraBounds.AlgebraicPointConditions.ExplicitConstantsFormCondition
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraBounds.AlgebraicPointConditions.DifferentiableOnIdentity
import P.PureShimuraBounds.AlgebraicPointConditions.EvalEqZero

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F
open PureShimura PureShimuraBounds.AlgebraicNumbersMatrixIntermediate MvPolynomial Filter

theorem uniformPoints_17 (lv : PureShimura.F.CanonicalHeightsImpl) (fr : mvPolynomialInProof_2.SubringAddSubgroupCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) (nu : mvPolynomialInProof_2.PrimrecPrimrecRelCondition_2) (psImpl : mvPolynomialInProof_2.SubMembershipClosedCondition) {D : Dt} {M k n c R : ℕ}
    {θ : MatrixMvPolynomialCondition D.n ℝ → Fin n → ℂ} {ζ' : ℂ} (M0 : 0 < M) (bs : GaloisActionOnPoints.BsImpl M k θ) (c2 : 2 ≤ c) (addBound : n * n ≤ R) (hboundaryEq : k * 2 ≤ R)
    (al : IsAlgebraicSubringCondition R ζ') (finrankIdentity_2 : ∀ r (G : MvPolynomial (Fin r) ℂ), matrixInProof_9 c G → ∃ H : MvPolynomial (Option (Fin r)) ℤ, TotalDegreeCondition R H ∧
      ∀ x, aeval (fun o => o.elim ζ' x) H = 0 ↔ eval x G = 0)
    (g2 : ∀ u, (∀ G, matrixInProof_9 c G → (∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) G = 0) → eval u G = 0) →
      ∀ k (P : MvPolynomial (Fin n) ℂ), P.IsHomogeneous k → (∀ y ∈ D.X, eval (θ y) P = 0) → eval u P = 0) :
    ∃ (r : ℕ) (θ' : Fin r → FrameMatrix D.L D.y₀ → ℂ), ModelInProof D.L D.y₀ θ' M R ζ' ∧ subgroupInProof D θ θ' ζ' 2 := by
  classical
  have le : D.subMembership M ≤ D.subMembership 1 := fun _ u => mvPolynomialInProof_2.subMembershipMembership lv (mvPolynomialInProof_2.subgroupEquiv_2 lv u)
  obtain ⟨d, d0, derivationRatFunc_2, up, totalDegreeIffEval⟩ := mvPolynomialInProof_2.AlgebraicNumbersMatrixIntermediate.subfieldIff lv fr ho le
  obtain ⟨⟨𝒯, b, one⟩, mvPolynomialInProof, pairIdentity, -, full⟩ := bs
  obtain ⟨m, hm⟩ : ∃ m : {t : Fin n // {t} ∈ 𝒯} → MvPolynomial (Fin n) ℂ, ∀ p, m p = X p.1 := ⟨_, fun _ => rfl⟩
  have valuationBound : ∀ y ∈ D.X, ∃ p, eval (θ y) (m p) ≠ 0 := fun y u => by
    obtain ⟨T, a, z⟩ := b.model.aevalIdentity_3 y u
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
    exact ⟨⟨t, a⟩, by simpa [hm] using z⟩
  have mp : ∀ p, (m p).IsHomogeneous 1 ∧ (∀ K, m p ∈ subringMvPolynomial_3 (Fin n) K) ∧
      (∃ Q, ∀ u, eval u (m p) = (∏ i ∈ {p.1}, u i) * eval u Q) ∧ ∀ u, eval u (m p) ≠ 0 → u ≠ 0 := fun p => by
    rw [hm]
    exact ⟨isHomogeneous_X _ _, fun _ => coeffMonomialExactsMem _, ⟨1, by simp⟩, fun u h z => h (by simp [z])⟩
  obtain ⟨r, zMod_4, ⟨e⟩⟩ : ∃ r ≤ R, Nonempty (Fin r ≃ {t : Fin n // {t} ∈ 𝒯} × Fin n) := ⟨_, (Fintype.card_prod _ _).le.trans
    ((Nat.mul_le_mul ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)) (Fintype.card_fin n).le).trans addBound),
    ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin r → MvPolynomial (Fin n) ℂ, ∀ s, μ s = m (e s).1 * X (e s).2 := ⟨_, fun _ => rfl⟩
  have hIsHomogeneousEqIsHomogeneousX : ∀ s, (μ s).IsHomogeneous 2 := fun s => by rw [hμ]; exact (mp _).1.mul (isHomogeneous_X _ _)
  have hMulMemIdentity_3 : ∀ K s, μ s ∈ subringMvPolynomial_3 (Fin n) K := fun K s => by rw [hμ]; exact mul_mem ((mp _).2.1 K) (coeffMonomialExactsMem _)
  obtain ⟨g, hg⟩ : ∃ g : {t : Fin n // {t} ∈ 𝒯} → Fin n → Fin r, ∀ p i, e (g p i) = (p, i) := ⟨fun p i => e.symm (p, i), fun _ _ => e.apply_symm_apply _⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ, ∀ y s, Θ y s = eval (θ y) (μ s) := ⟨_, fun _ _ => rfl⟩
  have res : ∀ y (t : ℂ) p, (t • Θ y) ∘ g p = (t * eval (θ y) (m p)) • θ y := fun y t p => funext fun i => by
    simp only [Function.comp, Pi.smul_apply, smul_eq_mul, hΘ, hμ, hg, map_mul, eval_X, mul_assoc]
  have supportEqAlgebraMap : ∀ y (t : ℂ) p {j} {P : MvPolynomial (Fin n) ℂ}, P.IsHomogeneous j →
      eval (t • Θ y) (rename (g p) P) = (t * eval (θ y) (m p)) ^ j * eval (θ y) P := fun y t p j P h => by
    rw [eval_rename, res, OptimalSubvarieties.mvPolynomialIdentity_2 h]
  have valuationLePow : ∀ y P, eval (θ y) (bind₁ μ P) = eval (Θ y) P := fun y P =>
    (OptimalSubvarieties.evalIdentity_8 _ _ _).trans (congrArg (eval · P) (funext fun s => (hΘ y s).symm))
  have nz : ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ p, eval (t • Θ y) (rename (g p) (m p)) ≠ 0 := fun y u t t0 => (valuationBound y u).imp fun p n =>
    (supportEqAlgebraMap y t p (mp p).1).trans_ne (mul_ne_zero (pow_ne_zero _ (mul_ne_zero t0 n)) n)
  have : ∀ s, ∃ f, IsForm D.L D.y₀ (D.subMembership M) (k * 2) f ∧
      ∀ y F, IsFrame D.L D.y₀ y F → f F = Θ y s / d F ^ (k * 2) := fun s => by
    have isHomogeneousIdentity : D.subringInProof_4 M (k * 2) (Θ · s) := by
      simp only [hΘ]
      exact ⟨mvPolynomialInProof_2.mvPolynomialMemMinpolyIdentity b.differentiableAtGtTop _, fun γ u y v => (congrArg (eval · (μ s)) (funext fun i => (pairIdentity i).2 γ u y v)).trans
        ((OptimalSubvarieties.mvPolynomialIdentity_2 (hIsHomogeneousEqIsHomogeneousX s) _ (θ y)).trans (congrArg (· * _) (pow_mul _ _ _).symm))⟩
    obtain ⟨Q, hQ⟩ := (mp (e s).1).2.2.1
    exact totalDegreeIffEval _ _ isHomogeneousIdentity.1.1 isHomogeneousIdentity.2 (mvPolynomialInProof_2.AlgebraicNumbersMatrixIntermediate.differentiableOnIdentity_2 lv ch nu M0 b (e s).1.2 (mvPolynomialInProof_2.mvPolynomialMemMinpolyIdentity b.differentiableAtGtTop (Q * X (e s).2)).2 isHomogeneousIdentity.2 fun y => by
      simp only [hΘ, hμ, map_mul, hQ, mul_assoc])
  choose θ' f1 f2 using this
  have finsuppStrictBound := fun y F h => pow_ne_zero (k * 2) (d0 y F h)
  have f3Impl : ∀ y F, IsFrame D.L D.y₀ y F → (θ' · F) = (d F ^ (k * 2))⁻¹ • Θ y := fun y F h =>
    funext fun s => (f2 s y F h).trans (div_eq_inv_mul _ _)
  have cn : ∀ W x, x ∈ cone D.L D.y₀ θ' W ↔ ∃ y ∈ W, y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ x = t • Θ y := fun W x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, h.1, _, mul_ne_zero s0 (inv_ne_zero (finsuppStrictBound y F h)), by rw [mul_smul, ← f3Impl y F h]; exact e⟩,
      fun ⟨y, a, u, t, t0, e⟩ => (derivationRatFunc_2 y u).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (finsuppStrictBound y F h), funext fun s => by
        rw [e, f2 s y F h, mul_assoc, mul_div_cancel₀ _ (finsuppStrictBound y F h)]; rfl⟩⟩
  have c1 : ∀ J ∈ D.X, ∀ P, (∀ x ∈ cone D.L D.y₀ θ' {J}, eval x P = 0) ↔ ∀ t : ℂ, t ≠ 0 → eval (t • Θ J) P = 0 := fun J u P =>
    ⟨fun h t t0 => h _ ((cn _ _).2 ⟨J, rfl, u, t, t0, rfl⟩), fun h x hx => by
      obtain ⟨_, rfl, -, t, t0, rfl⟩ := (cn _ _).1 hx
      exact h t t0⟩
  have gi : ∀ p, Function.Injective (g p) := fun p i j h => (Prod.ext_iff.1 ((hg p i).symm.trans ((congrArg e h).trans (hg p j)))).2
  choose H2 r2 h2 using fun p => finrankIdentity_2 _ (rename (g p) (m p)) (by rw [hm, rename_X]; exact matrixMvPolynomial_2 (one_le_two.trans c2) _)
  refine ⟨r, θ', ⟨zMod_4, ⟨_, mul_pos mvPolynomialInProof two_pos, hboundaryEq, f1, fun j f hf x hx => ?_⟩, fun h => ?_, fun J a J' a' h => ?_, algebraMapEqZero_3 al,
    {H | TotalDegreeCondition R H ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → aeval (fun o => o.elim ζ' (t • Θ y)) H = 0}, Set.range H2, ?_,
    Set.ext fun x => (cn _ x).trans ⟨?_, ?_⟩⟩, fun K _ δ V => ⟨?_, ?_⟩⟩
  · obtain ⟨y, -, u, t, t0, rfl⟩ := (cn _ _).1 hx
    obtain ⟨p, n⟩ := nz y u t t0
    obtain ⟨φ, a, c⟩ := up f _ hf
    obtain ⟨P, h, ePImpl⟩ := full (1 * j + j) φ ⟨(psImpl D _ le).1 ⟨_, a⟩, by
      rw [show k * (1 * j + j) = k * 2 * j by ring]; exact a.2.1⟩
    refine ⟨1 * j, rename (g p) P, rename (g p) (m p) ^ j, h.rename_isHomogeneous, (mp p).1.rename_isHomogeneous.pow j,
      by rw [map_pow]; exact pow_ne_zero _ n, fun J F hF => ?_⟩
    rw [f3Impl J F hF, map_pow, supportEqAlgebraMap _ _ _ h, supportEqAlgebraMap _ _ _ (mp p).1, ← ePImpl J hF.1, ← c J F hF, pow_mul (d F) (k * 2) j]
    have w := finsuppStrictBound J F hF
    generalize d F ^ (k * 2) = v at w ⊢
    generalize eval (θ J) (m p) = a
    obtain ⟨b, rfl⟩ : ∃ b, a = v * b := ⟨_, (mul_inv_cancel_left₀ w a).symm⟩
    rw [inv_mul_cancel_left₀ w]
    ring
  · obtain ⟨y, -, u, t, t0, e0⟩ := (cn _ _).1 h
    obtain ⟨p, n⟩ := nz y u t t0
    rw [eval_rename, ← e0] at n
    exact (mp p).2.2.2 _ n rfl
  · obtain ⟨y, hy, -, t, t0, e1⟩ := (cn _ _).1 (h.ge ((cn _ _).2 ⟨J', rfl, a', 1, one_ne_zero, rfl⟩))
    rw [show y = J from hy] at e1
    obtain ⟨p, n⟩ := valuationBound J' a'
    have q := (res J' 1 p).symm.trans ((congrArg (· ∘ g p) e1).trans (res J t p))
    rw [one_mul] at q
    exact (b.sep J a J' a').1 ⟨_, mul_ne_zero (inv_ne_zero n) (left_ne_zero_of_smul
      (q.symm.trans_ne (smul_ne_zero n (b.model.ne J' a')))), by rw [mul_smul, ← q, inv_smul_smul₀ n]⟩
  · rintro _ (h | ⟨i, rfl⟩)
    exacts [h.1, r2 i]
  · rintro ⟨y, -, u, t, t0, rfl⟩
    exact ⟨fun H h => h.2 y u t t0, (nz y u t t0).elim fun p n => ⟨_, ⟨p, rfl⟩, (h2 p _).not.2 n⟩⟩
  · rintro ⟨h, _, ⟨p, rfl⟩, n⟩
    replace n : eval (x ∘ g p) (m p) ≠ 0 := (eval_rename _ _ _).symm.trans_ne ((h2 p _).not.1 n)
    replace h : ∀ G, matrixInProof_9 c G → (∀ y ∈ D.X, ∀ t : ℂ, eval (t • Θ y) G = 0) → eval x G = 0 := fun G a v =>
      let ⟨H, s, e⟩ := finrankIdentity_2 _ G a
      (e x).1 (h H ⟨s, fun y u t _ => (e _).2 (v y u t)⟩)
    obtain ⟨Q, hQ⟩ := (mp p).2.2.1
    obtain ⟨y, u, l, analyticAtInProof, el⟩ := b.model.image (x ∘ g p) ((mp p).2.2.2 _ n) ⟨_, p.2, left_ne_zero_of_mul ((hQ _).symm.trans_ne n)⟩
      (g2 _ fun G a v => (eval_rename _ _ _).symm.trans (h _ (matrixRename (one_le_two.trans c2) (gi p) a) fun y u t => by
        rw [eval_rename, res]; exact evalEqZero_33 (v y u) _))
    refine ⟨y, u, u, _, div_ne_zero (pow_ne_zero 2 analyticAtInProof) n, funext fun s => ?_⟩
    have : eval x (X s * rename (g p) (m p) - rename (g p) (μ s)) = 0 := h _
      (by simp only [hμ, hm, map_mul, rename_X]; exact matrixMvPolynomial_20 c2 _ _ _ _) fun y u t => by
        rw [map_sub, map_mul, eval_X, supportEqAlgebraMap _ _ _ (mp p).1, supportEqAlgebraMap _ _ _ (hIsHomogeneousEqIsHomogeneousX s), ← hΘ, Pi.smul_apply, smul_eq_mul]
        ring
    rw [map_sub, map_mul, eval_X, eval_rename, eval_rename, sub_eq_zero] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, this, el, OptimalSubvarieties.mvPolynomialIdentity_2 (hIsHomogeneousEqIsHomogeneousX s), hΘ]
  · rintro ⟨𝒮, h, rfl⟩
    refine ⟨{Q | ∃ P ∈ 𝒮, ∃ n ≤ P.totalDegree, Q = bind₁ μ (homogeneousComponent n P)}, ?_, Set.ext fun J => and_congr_right fun u =>
      ⟨fun w => ?_, fun w P a => (c1 J u P).2 ((aevalNeIdeal P _).2 fun n l => (valuationLePow J _).symm.trans (w _ ⟨P, a, n, l, rfl⟩))⟩⟩ <;>
      rintro _ ⟨P, a, n, l, rfl⟩
    · exact ⟨⟨_, Nat.mul_le_mul_left _ (l.trans (Nat.cast_le.1 (h P a).1)), (homogeneousComponent_isHomogeneous n P).aeval _ hIsHomogeneousEqIsHomogeneousX⟩,
        coeffIff_3.1 (bindInProof_2 (homogeneousComponentMembership n (coeffIff_3.2 (h P a).2)) (hMulMemIdentity_3 K))⟩
    · exact (valuationLePow J _).trans ((aevalNeIdeal P _).1 ((c1 J u P).1 (w P a)) n l)
  · rintro ⟨𝒮, h, rfl⟩
    refine ⟨{Q | ∃ P ∈ 𝒮, ∃ p, Q = rename (g p) P}, ?_, Set.ext fun J => and_congr_right fun u => ⟨fun w => ?_, fun w P a => ?_⟩⟩
    · rintro _ ⟨P, a, p, rfl⟩
      obtain ⟨⟨n, l, v⟩, o⟩ := h P a
      exact ⟨Nat.cast_le.2 (v.rename_isHomogeneous.totalDegree_le.trans (l.trans (Nat.le_mul_of_pos_left δ two_pos))),
        coeffIff_3.1 (overRename _ (coeffIff_3.2 o))⟩
    · rintro _ ⟨P, a, p, rfl⟩
      obtain ⟨⟨n, -, v⟩, -⟩ := h P a
      exact (c1 J u _).2 fun t _ => (supportEqAlgebraMap _ _ _ v).trans (mul_eq_zero_of_right _ (w P a))
    · obtain ⟨⟨n, -, v⟩, -⟩ := h P a
      obtain ⟨p, q⟩ := valuationBound J u
      exact (mul_eq_zero.1 ((supportEqAlgebraMap J 1 p v).symm.trans ((c1 J u _).1 (w _ ⟨P, a, p, rfl⟩) 1 one_ne_zero))).resolve_left
        (pow_ne_zero _ (mul_ne_zero one_ne_zero q))

attribute [local irreducible] A
theorem matrixEqOne_31 (D : Dt) : submoduleInProof_31 D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.subDep 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [matrixInProof_4, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
theorem transLeZeroLeOne {G : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (nm : ExplicitInequalitiesImpl G S) {D : Dt} {M R : ℕ} (sd : mvPowerSeries_3 D R) (l : subringInProof M R) :
    ElimCardValuationSubringCondition (G R) (MatrixCardCondition D.X ((S.C D).θ M) ((S.C D).θ M)) := by
  have R1Impl : 1 ≤ R := l.1.trans_le l.2.2
  have z : IsAlgebraicSubringCondition R (0 : ℝ) := polynomialXSubCNeZero_2 (n := 0) R1Impl zero_le_one Int.cast_zero.symm
  have d := nm.grImpl D D 1 0 M M R sd sd l l (fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [polynomialXSubCNeZero_2 (n := 1) R1Impl le_rfl Int.cast_one.symm, polynomialXSubCNeZero_2 (n := 0) R1Impl zero_le_one Int.cast_zero.symm]) (fun _ => z) (matrixEqOne_31 D)
  simpa only [matrixInProof_4, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero] using d
theorem wittVectorAddSubmonoid {K α : Type} [Field K] [LstSubgroupCondition K α] {T : intermediateFieldInProof K} {S : T.W → α → Prop} {b c : ℕ} (h : EqvAddSubmonoidCondition T b S) (l : b ≤ c) : EqvAddSubmonoidCondition T c S :=
  fun w a w' a' e => h w a w' a' fun P Q p q => e P Q (matrixInProof_151 p l) (matrixInProof_151 q l)
theorem wittVector_3 {K α β : Type} [Field K] [LstSubgroupCondition K α] [LstSubgroupCondition K β] {b : ℕ} (l : 1 ≤ b) : addSubmonoidInProof K b fun a : α × β => (a.2, a.2) := by
  rintro (j | j) <;> refine ⟨X (.inr j), matrixMvPolynomial_2 l _, fun a => ?_⟩ <;> rw [ev, eval_X] <;> rfl
theorem evalEqZero_30 (evalIdentity_4 : K.MvPolynomialTotalDegreeCondition_3 ℂ) (colLeSpan : K.ContainsSpecialLinearCardCondition) {α : Type} {Y : Set α} {n b b₀ : ℕ} {θ : α → Fin n → ℂ} (B : ContainsSpecialLinearImpl b) (f : b₀ ≤ b)
    (r1 : n ≤ b) (d : ElimCardValuationSubringCondition b₀ (MatrixCardCondition Y θ θ)) (u : Fin n → ℂ)
    (hu : ∀ G, matrixInProof_9 (A 11 b) G → (∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) G = 0) → eval u G = 0)
    (j : ℕ) (P : MvPolynomial (Fin n) ℂ) (p : P.IsHomogeneous j) (v : ∀ y ∈ Y, eval (θ y) P = 0) : eval u P = 0 := by
  have c0 : contDiffAtEqFderiv ℂ Unit = 0 := by
    unfold contDiffAtEqFderiv
    exact (Fintype.card_congr (β := Empty) (Equiv.refl _)).trans (by simp)
  have c1 : contDiffAtEqFderiv ℂ (Unit × (Fin n → ℂ)) = n := by
    unfold contDiffAtEqFderiv
    exact (Fintype.card_congr (β := (Empty ⊕ Fin n × Unit)) (Equiv.refl _)).trans (by simp)
  have c2 : contDiffAtEqFderiv ℂ ((Fin n → ℂ) × (Fin n → ℂ)) = n + n := by
    unfold contDiffAtEqFderiv
    exact (Fintype.card_congr (β := (Fin n × Unit ⊕ Fin n × Unit)) (Equiv.refl _)).trans (by simp)
  have d0 : ElimCardValuationSubringCondition (A 1 b) (MatrixCardCondition Y θ θ) := wittVectorAddSubmonoid d (ValInvImpTheory.powIdentity_2 f)
  have q : addSubmonoidInProof ℂ (A 1 b) fun a : Unit × (Fin n → ℂ) => (a.2, a.2) := wittVector_3 (ValInvImpTheory.coeffEqSupport B (by decide))
  have d' : ElimCardValuationSubringCondition (A 1 (A 1 b)) fun a : Unit × (Fin n → ℂ) => MatrixCardCondition Y θ θ (a.2, a.2) :=
    (evalIdentity_4 _ _ (A 1 b) (ValInvImpTheory.factorialBound B) (c1.le.trans (ValInvImpTheory.powIdentity_2 r1)) (c2.le.trans (ValInvImpTheory.ad (j := 0) B (ValInvImpTheory.powIdentity_2 r1) (ValInvImpTheory.powIdentity_2 r1)))).2.2.2.2.2.2
      intermediateFieldInProof_2 _ _ q d0
  have I : vanishingIdeal ℂ {x | MatrixCardCondition Y θ θ (x, x)} =
      Ideal.span {G ∈ vanishingIdeal ℂ {x | MatrixCardCondition Y θ θ (x, x)} | matrixInProof_9 (A 9 (A 1 (A 1 b))) G} :=
    ((colLeSpan Unit (Fin n) _ _ () (ValInvImpTheory.factorialBound (ValInvImpTheory.factorialBound B)) (c0.le.trans (Nat.zero_le _))
      ((Fintype.card_fin n).le.trans (ValInvImpTheory.powIdentity_2 (ValInvImpTheory.powIdentity_2 r1))) d').2 _ (Set.mem_insert _ _)).2 fun j => j.elim
  rw [ValInvImpTheory.addIdentity_4, ValInvImpTheory.addIdentity_4] at I
  have mem : ∀ P, P ∈ vanishingIdeal ℂ {x | MatrixCardCondition Y θ θ (x, x)} ↔ ∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) P = 0 := fun P =>
    ⟨fun h y u s s0 => h _ ⟨y, u, s, s, s0, s0, rfl⟩, fun h x ⟨y, u, s, _, s0, _, e⟩ =>
      (congrArg (eval · P) (congrArg Prod.fst e)).trans (h y u s s0)⟩
  exact (Ideal.span_le (I := RingHom.ker (eval u))).2 (fun G q => hu G q.2 ((mem G).1 q.1))
    (I.le ((mem P).2 fun y w s _ => (OptimalSubvarieties.mvPolynomialIdentity_2 p s _).trans (mul_eq_zero_of_right _ (v y w))))
theorem pairIdentityContainsSpecialLinear_2 (lv : PureShimura.F.CanonicalHeightsImpl) (fr : mvPolynomialInProof_2.SubringAddSubgroupCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) (nu : mvPolynomialInProof_2.PrimrecPrimrecRelCondition_2) (psImpl : mvPolynomialInProof_2.SubMembershipClosedCondition) (denIsIntegral : K.IsIntegralFactorialCondition) (fl : K.ContainsSpecialLinearNcardCondition)
    (evalIdentity_4 : K.MvPolynomialTotalDegreeCondition_3 ℂ) (colLeSpan : K.ContainsSpecialLinearCardCondition) (F : ℕ → ℕ) (g : SubmoduleCompletionPairIdentityData F) : PureShimuraBounds.AlgebraicNumbersIsAlgebraicCondition (casesZero F) := fun D C M R sd notBallCountable l => by
  obtain ⟨S, nm, rfl, -⟩ := notBallCountable.linearIndependentEqInl notBallCountable
  obtain ⟨r1, ⟨k, k1Impl, bs⟩, -, z1Impl, -⟩ := nm.nm D M R sd l
  have d := transLeZeroLeOne nm sd l
  have f := g.pairIdentity R
  have B : ContainsSpecialLinearImpl (F R) := le_trans (ValInvImpTheory.factorialBound (j := 9) sd.1) (g.le R)
  have N : A (15 + 1) (F R) ≤ casesZero F R := ValInvImpTheory.leRflSuccLe g.tosubmoduleCompletion (by decide)
  generalize subfieldInProof_4 R = b₀ at d f r1 k1Impl z1Impl
  generalize casesZero F R = R' at N ⊢
  generalize F R = b at f B N
  replace r1 := r1.trans f
  obtain ⟨-, -, ζ', a1, -, a2, a3, -⟩ := fl (A 11 b) {z | IsAlgebraicSubringCondition (A 11 b) z} (ValInvImpTheory.factorialBound B) fun _ h => h
  have e : A 1 (A 11 b) ≤ A 14 b := ValInvImpTheory.addIdentity_4.le.trans (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))
  obtain ⟨r, θ', h⟩ := uniformPoints_17 lv fr ho ch nu psImpl l.1 bs (ValInvImpTheory.coeffEqSupport (j := 11) B (by decide)) ((ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 r1) (ValInvImpTheory.powIdentity_2 r1)).trans N)
    ((ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 (k1Impl.trans f)) (ValInvImpTheory.coeffEqSupport B (by decide))).trans N) (impOfNatLe a1 ((ValInvImpTheory.up e).trans N))
    (fun _ _ => finrankIdentity_2 denIsIntegral a3 ((ValInvImpTheory.ad B (ValInvImpTheory.up e) (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))).trans N) ((ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.traceEqZero B e) (ValInvImpTheory.up e)).trans N))
    (evalEqZero_30 evalIdentity_4 colLeSpan B f r1 d)
  exact ⟨_, (ValInvImpTheory.coeffEqSupport B (by decide)).trans N, r, θ', ζ', a2.ge (IntermediateField.subset_adjoin _ _ (impOfNatLe z1Impl (ValInvImpTheory.powIdentity_2 f))), h⟩
end PureShimuraBounds.F
