import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymLastCases
import P.SiegelModularVarieties.ThetaSeriesAnalysis.SmoothIdealSubring

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.C.SubringCharZeroCondition_2
open SiegelOptimalBounds SiegelOptimalBounds.BallEvalCondition_2 ModularRelationBounds.K ModularRelationBounds.K.FderivProdMkDivImTheory ModularRelationBounds.K.ContDiffFstContinuousInvFunTheory ModularRelationBounds.K.OfIsUnitDetFinrankEqOneIffTheory ModularRelationBounds.K.CompContDiffOnImCLMTheory ModularRelationBounds.K.SqLtOneIffAbsLtOneCompContDiffOnTheory Set Module Function Filter Topology
open MaxSynthPendingDepthDifferentiableTheory (submoduleInProof_4 W pull subringInProof_5)

theorem addSubmonoidGt_7 {X Y : Type} {C : HasDerivAtCondition X} {D : HasDerivAtCondition Y} (φ : Y → X) (e : ℕ) (hU : MapsTo φ D.U C.U)
    (hG : ∀ g ∈ C.G, addSubmonoidInProof D e fun y => g (φ y)) {d : ℕ} {f : X → ℝ} (h : addSubmonoidInProof C d f) : addSubmonoidInProof D (e * d) fun y => f (φ y) := by
  induction h with
  | const c => exact .const c
  | gen hg => rw [mul_one]; exact hG _ hg
  | add _ _ a b => exact .add a b
  | mul _ _ a b => rw [mul_add]; exact .mul a b
  | mono h _ a => exact .mono (Nat.mul_le_mul_left e h) a
  | congr h _ a => exact .congr (fun y hy => h _ (hU hy)) a

theorem coeffIdentityUniv {X κ V : Type} [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℝ V] {C : HasDerivAtCondition X} {d : ℕ} {F : X → κ → V}
    (h : ∀ i, AddSubmonoidNormedAddCommGroup C d fun x => F x i) : AddSubmonoidNormedAddCommGroup C d F := fun l => by
  classical
  refine .congr (fun p _ => ?_) (coeffIdentity_14 Finset.univ fun w => h w (l.comp (.single ℝ (fun _ => V) w)))
  rw [← ContinuousLinearMap.sum_comp_single (L := l)]

section
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ V]

theorem adjoinLeSubmodule (hd : finrank ℝ X = finrank ℝ V) {Ψ : X × ℝ → V} (hΨ : ∀ x, ContDiffAt ℝ 1 Ψ (x, 0)) {p : X × ℝ → Prop}
    (hp : ∀ x, ∀ᶠ y in 𝓝 ((x, 0) : X × ℝ), p y) (P : Finset X)
    (hP : ∀ x ∈ P, Ψ (x, 0) = 0 ∧ Injective (fderiv ℝ (fun x => Ψ (x, 0)) x)) :
    ∃ q > 0, ∃ Z : Finset X, P.card ≤ Z.card ∧ ∀ x ∈ Z, (∀ᶠ y in 𝓝 x, p (y, q)) ∧ Ψ (x, q) = 0 ∧
      Injective (fderiv ℝ (fun x => Ψ (x, q)) x) := by
  classical
  let U := interior {y | p y ∧ ContDiffAt ℝ 1 Ψ y}
  have iff : ∀ x q, ContDiffAt ℝ 1 Ψ (x, q) → (Injective (fderiv ℝ (fun y : X × ℝ => (Ψ y, y.2)) (x, q)) ↔
      Injective (fderiv ℝ (fun x => Ψ (x, q)) x)) := fun x q h => by
    have d := (h.differentiableAt one_ne_zero).hasFDerivAt
    rw [(d.prodMk hasFDerivAt_snd).fderiv, HasFDerivAt.fderiv (f := fun x => Ψ (x, q))
      (d.comp x (hasFDerivAt_prodMk_left x q)), injective_iff_map_eq_zero, injective_iff_map_eq_zero]
    refine ⟨fun k ξ e => congrArg Prod.fst (k (ξ, 0) (Prod.ext e rfl)), fun k ζ e => ?_⟩
    have e2 : ζ.2 = 0 := congrArg Prod.snd e
    have e3Impl : ζ = (ζ.1, 0) := Prod.ext rfl e2
    exact Prod.ext (k ζ.1 ((congrArg (fderiv ℝ Ψ (x, q)) e3Impl.symm).trans (congrArg Prod.fst e))) e2
  have op := isOpenInProof_3 (N := P.card) (U := U) (Φ := fun y : X × ℝ => (Ψ y, y.2)) (by simp [hd]) isOpen_interior
    fun y hy => ((interior_subset hy).2.prodMk contDiffAt_snd).contDiffWithinAt
  have m : ((0, 0) : V × ℝ) ∈ IsClosedIsOpenCondition U (fun y : X × ℝ => (Ψ y, y.2)) P.card :=
    ⟨P.image fun x => (x, 0), (Finset.card_image_of_injective P (Prod.mk_left_injective 0)).ge,
      Finset.forall_mem_image.2 fun x hx => ⟨⟨mem_interior_iff_mem_nhds.2 ((hp x).and ((hΨ x).eventually (by simp))),
        (iff x 0 (hΨ x)).2 (hP x hx).2⟩, Prod.ext (hP x hx).1 rfl⟩⟩
  obtain ⟨q, ⟨Z, z1Impl, z2Impl⟩, q0⟩ := ((((Continuous.prodMk_right (0 : V)).tendsto (0 : ℝ)).eventually
    (op.mem_nhds m)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
  have e : ∀ y ∈ Z, y = (y.1, q) := fun y hy => Prod.ext rfl (Prod.ext_iff.1 (z2Impl y hy).2).2
  refine ⟨q, q0, Z.image Prod.fst, z1Impl.trans (Finset.card_image_of_injOn fun a ha b hb h => by
    rw [e a ha, e b hb, h]).ge, Finset.forall_mem_image.2 fun y hy => ?_⟩
  have k := z2Impl y hy
  rw [e y hy] at k
  exact ⟨((Continuous.prodMk_left q).tendsto y.1).eventually (mem_of_superset (mem_interior_iff_mem_nhds.1 k.1.1)
    fun _ h => h.1), (Prod.ext_iff.1 k.2).1, (iff _ _ (interior_subset k.1.1).2).1 k.1.2⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] in
theorem evalIdentity_39 {Y A B Λ : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (π : Y →L[ℝ] X) (σ : Y →L[ℝ] Λ)
    (h0 : ∀ ζ, π ζ = 0 → σ ζ = 0 → ζ = 0) {F : X × A → V} (hF : Differentiable ℝ F) {g : B → A} {τ : Λ → B} {u : X → B}
    {y : Y} (e : τ (σ y) = u (π y)) (hg : DifferentiableAt ℝ g (τ (σ y))) {τ' : Λ →L[ℝ] B} (hτ : HasFDerivAt τ τ' (σ y))
    (hu : DifferentiableAt ℝ u (π y)) (i1Impl : ∀ ξ, τ' ξ = 0 → ξ = 0)
    (i2Impl : Injective (fderiv ℝ (fun x => F (x, g (u x))) (π y))) :
    Injective (fderiv ℝ (fun y => (F (π y, g (τ (σ y))), τ (σ y) - u (π y))) y) := by
  have a := hτ.comp y σ.hasFDerivAt
  have hg' : HasFDerivAt g (fderiv ℝ g (τ (σ y))) (u (π y)) := e ▸ hg.hasFDerivAt
  have hF' : HasFDerivAt F (fderiv ℝ F (π y, g (τ (σ y)))) (π y, g (u (π y))) := e ▸ (hF _).hasFDerivAt
  rw [HasFDerivAt.fderiv (f := fun x => F (x, g (u x)))
    (hF'.comp (π y) ((hasFDerivAt_id (π y)).prodMk (hg'.comp (π y) hu.hasFDerivAt))), injective_iff_map_eq_zero] at i2Impl
  rw [HasFDerivAt.fderiv (f := fun y => (F (π y, g (τ (σ y))), τ (σ y) - u (π y)))
    (((hF (π y, g (τ (σ y)))).hasFDerivAt.comp y (π.hasFDerivAt.prodMk (hg.hasFDerivAt.comp y a))).prodMk
      (a.sub (hu.hasFDerivAt.comp y π.hasFDerivAt))), injective_iff_map_eq_zero]
  intro ζ k
  have k2Impl : τ' (σ ζ) = fderiv ℝ u (π y) (π ζ) := sub_eq_zero.1 (Prod.ext_iff.1 k).2
  have k1Impl : fderiv ℝ F (π y, g (τ (σ y))) (π ζ, fderiv ℝ g (τ (σ y)) (τ' (σ ζ))) = 0 := (Prod.ext_iff.1 k).1
  rw [k2Impl] at k1Impl
  have k3 := i2Impl (π ζ) k1Impl
  exact h0 ζ k3 (i1Impl _ (by rw [k2Impl, k3, map_zero]))
end

variable {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] {L : List (submoduleInProof_4 Λ)} {c b : ℕ}

theorem finProdFinEquivProdCongr {m : ℕ} (hb : 16 ≤ b) (h : SubmoduleCardCondition_3 L c b) (hm : m ≤ b) (e₀ : Fin m × Λ ↪ I) : SubmoduleCardCondition_3 (isRelPrimeBind e₀ L) (c + 1) b := by
  intro κ _ _ n e S H P h1 h2 h3 hH hP
  have a := primrecGtPair (hb.trans h1)
  have s : S * S ≤ S ^ 4 := by nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  have s' : S ≤ S * S := by nlinarith
  refine (h κ (n * m) (((finProdFinEquiv.symm.prodCongr (Equiv.refl Λ)).trans (Equiv.prodAssoc _ _ _)).toEmbedding.trans
    (((Embedding.refl _).prodMap e₀).trans e)) (2 ^ S) H P (by omega) (by omega)
    ((Nat.mul_le_mul h3 (hm.trans h1)).trans (by omega)) (fun i => monotoneInProof_12 _ (by omega) (lieSub_3 (fun u hu => ?_) (hH i)))
    hP).trans (addIdentity_15 c 1 S).le
  obtain ⟨i, _, h', rfl⟩ := pullIff_3.1 hu
  obtain ⟨k, f, hf, rfl⟩ := pullIff_3.1 h'
  exact pullIff_3.2 ⟨finProdFinEquiv (i, k), f, hf, funext fun x => congrArg f (funext fun j => by simp)⟩

omit [DecidableEq I] in
theorem submoduleSubring_4 : ∀ u ∈ submoduleInProof_190 I, subringInProof_5 u := by
  intro u hu k
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hu
  have p : ∀ x : I → ℝ, 0 < 1 + x l * x l := fun x => by nlinarith [mul_self_nonneg (x l)]
  exact ((contDiff_const.add ((contDiff_apply ℝ ℝ l).mul (contDiff_apply ℝ ℝ l))).sqrt fun x => (p x).ne').inv
    fun x => (Real.sqrt_pos.2 (p x)).ne'

theorem submodulePull (hb : 16 ≤ b) (h : SubmoduleCardCondition_3 L c b) (hL : ∀ u ∈ L, subringInProof_5 u) (hI : Fintype.card I ≤ b) (e : I → Λ) :
    SubmoduleCardCondition_3 (L ++ (submoduleInProof_190 I).map (pull e)) (c + 1) b := by
  have p : ∀ s : ℝ, 0 < 1 + s * s := fun s => by nlinarith [mul_self_nonneg s]
  have analyticAtEqDet := idealIffMono Λ L
  refine smoothIdealSubring Λ L _ c b I (fun l x => ((√(1 + x (e l) * x (e l)))⁻¹ : ℝ))
    (fun l k x => (if k = 2 then 1 else 0) * ((1 + x (e l) * x (e l) : ℝ) : ℂ) + if k = 0 then -1 else 0) hb h hL hI
    (fun l k => Complex.ofRealCLM.contDiff.comp (submoduleSubring_4 _ (List.mem_map.2 ⟨e l, by simp, rfl⟩) k)) (fun l k => ?_)
    (fun l x => ?_) (fun l => (dense_univ).mono fun x _ => ?_) fun u hu => ?_
  · have x1 : addSubmonoidInProof (idealInProof_7 L) 1 fun x => x (e l) := .gen (Or.inl ⟨e l, rfl⟩)
    have x2Impl := (analyticAtEqDet 2 0 0 0).2.1 _ (fMemPow (.add (.mono (Nat.zero_le _) (.const 1)) (.mul x1 x1)))
    exact ((analyticAtEqDet b 0 _ _).2.2.1 (((analyticAtEqDet _ b _ 0).2.2.1 (((analyticAtEqDet 0 2 _ _).2.2.1 ((analyticAtEqDet 0 0 0 0).1 _)).2.2.1 x2Impl)).1
      (by omega))).2.1 ((analyticAtEqDet b 0 0 0).1 _)
  · have : ((1 + x (e l) * x (e l) : ℝ) : ℂ) * ((√(1 + x (e l) * x (e l)))⁻¹ : ℝ) ^ 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_pow, Real.sq_sqrt (p _).le, mul_inv_cancel₀ (p _).ne']; rfl
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_range,
      if_pos (show 2 < b + 1 by omega), if_pos (show 0 < b + 1 by omega), this, pow_zero, mul_one, add_neg_cancel]
  · rw [mem_setOf_eq, Finset.sum_eq_single 1 (fun k _ hk => by simp [hk]) fun hk => absurd (Finset.mem_range.2 (by omega)) hk]
    rw [if_pos rfl, if_neg (by norm_num), add_zero, one_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 (p _).ne'))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (p _)).ne')))
  · rcases List.mem_append.1 hu with hu | hu
    · exact .inl hu
    obtain ⟨_, h', rfl⟩ := List.mem_map.1 hu
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 h'
    exact .inr ⟨l, .inl rfl⟩

theorem mvPolynomialIffHyperfilter : SubringCharZeroCondition_2 := by
  intro I Λ N B ν _ _ _ _ _ _ _ L L' c b T Y f φ Φ hb h hL hI hN hΛ hB hT hOneMulVecIdentity hY hf hφ hΦ ev hE κ _ _ n e S H P h1 h2 h3 hH hP
  classical
  let ε := Fintype.equivFin N
  let e₀ : Fin (Fintype.card N) × Λ ↪ I ⊕ N × Λ := (ε.symm.prodCongr (Equiv.refl Λ)).toEmbedding.trans .inr
  have s0 := subringInProof_202 e₀ hL
  have k1Impl := submodulePull hb (finProdFinEquivProdCongr hb h hN e₀) s0 hI Sum.inl
  have s1 : ∀ u ∈ isRelPrimeBind e₀ L ++ (submoduleInProof_190 I).map (pull Sum.inl), subringInProof_5 u := fun u hu => (List.mem_append.1 hu).elim (s0 u) fun hu k => by
    obtain ⟨u, h', rfl⟩ := List.mem_map.1 hu
    exact (submoduleSubring_4 u h' k).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)
  let e₁ : Fin n × (I ⊕ N × Λ) ↪ κ ⊕ Fin n × N × Λ := (Equiv.prodSumDistrib _ _ _).toEmbedding.trans (e.sumMap (.refl _))
  have smImpl := smoothIdeal (subringInProof_202 e₁ s1)
  have sc := smoothIdeal (subringInProof_202 e (submoduleSubring_4 (I := I)))
  have logLeFinrank := idealGtMax k1Impl s1 e₁ h1 h3 (2 ^ S) PUnit
  have m1 : ∀ {d} {u : (κ → ℝ) → ℝ}, addSubmonoidInProof (idealInProof_7 (isRelPrimeBind e (submoduleInProof_190 I))) d u →
      addSubmonoidInProof (idealInProof_7 (isRelPrimeBind e₁ (isRelPrimeBind e₀ L ++ (submoduleInProof_190 I).map (pull Sum.inl)))) d fun y => u (y ∘ .inl) := fun hu =>
    addSubmonoidGt (C := idealInProof_7 _) (D := idealInProof_7 _) _ (fun _ _ => trivial) (by
      rintro _ (⟨j, rfl⟩ | u)
      · exact Or.inl ⟨.inl j, rfl⟩
      obtain ⟨i, u, hu, rfl⟩ := pullIff_3.1 u
      exact Or.inr (pullIff_3.2 ⟨i, _, List.mem_append_right _ (List.mem_map_of_mem hu), rfl⟩)) hu
  have prodEqMul : ∀ (w : Fin n × N) {u : submoduleExt Λ}, StdElimCondition L b u → AddSubmonoidNormedAddCommGroup (idealInProof_7 (isRelPrimeBind e₁ (isRelPrimeBind e₀ L ++ (submoduleInProof_190 I).map (pull Sum.inl)))) b
      fun y => u (y ∘ fun l => .inr (w.1, w.2, l)) := fun w u hu l =>
    addSubmonoidGt (C := idealInProof_7 L) (D := idealInProof_7 _) _ (fun _ _ => trivial) (by
      rintro f' (⟨j, rfl⟩ | u)
      · exact Or.inl ⟨_, rfl⟩
      exact Or.inr (pullIff_3.2 ⟨w.1, _, List.mem_append_left _ (pullIff_3.2 ⟨ε w.2, _, u, rfl⟩),
        funext fun x => congrArg f' (funext fun j =>
          congrArg (fun k => x (.inr (w.1, k, j))) (ε.symm_apply_apply w.2))⟩)) (idealIff_5.1 hu l)
  have hU : ∀ y, y ∈ (idealInProof_7 (isRelPrimeBind e₁ (isRelPrimeBind e₀ L ++ (submoduleInProof_190 I).map (pull Sum.inl)))).U := fun _ => trivial
  generalize idealInProof_7 (isRelPrimeBind e₁ (isRelPrimeBind e₀ L ++ (submoduleInProof_190 I).map (pull Sum.inl))) = C at smImpl logLeFinrank m1 prodEqMul hU
  obtain ⟨F, f1, -, f3Impl⟩ := idealEqZero_5 hE submoduleSubring_4 hφ e (fun x (w : Fin n × N × ν) => φ w.2 (x ∘ fun j => e (w.1, j)))
    (fun i a => ⟨.proj (i, a), fun _ => rfl⟩) hH hP
  have cF : ContDiff ℝ 1 F := contDiffOn_univ.1 ((contDiffOnInProof (smoothInProof sc) f1).mono fun _ _ => ⟨trivial, trivial⟩)
  have pr : ∀ i, ContDiff ℝ 1 fun p : (κ → ℝ) × ℝ => (p.1 ∘ fun j => e (i, j), p.2) := fun i =>
    (contDiff_pi.2 fun j => (contDiff_apply ℝ ℝ _).comp contDiff_fst).prodMk contDiff_snd
  obtain ⟨q, q0, Z, z1Impl, z2Impl⟩ := adjoinLeSubmodule rfl
    (Ψ := fun p => F (p.1, fun w : Fin n × N × ν => Φ w.2 (p.1 ∘ fun j => e (w.1, j), p.2)))
    (fun x => cF.contDiffAt.comp _ (contDiffAt_fst.prodMk (contDiffAt_pi.2 fun w =>
      (hΦ w.2 _).1.comp (x, 0) (pr w.1).contDiffAt)))
    (fun x => eventually_all.2 fun i => ((pr i).continuous.tendsto (x, 0)).eventually (ev _)) P fun x hx => by
      simp only [(hΦ _ _).2]; exact ⟨(f3Impl x hx).2, (f3Impl x hx).1.2⟩
  choose! t ht using fun x hx (w : Fin n × N) => ((z2Impl x hx).1.self_of_nhds w.1 q0 w.2).1
  have a := primrecGtPair (hb.trans h1)
  have s : S * (S * S) + S * S ≤ S ^ 4 := by
    nlinarith [show S ^ 4 = S * S * (S * S) by ring, Nat.mul_le_mul_right (S * S) (show 16 * S ≤ S * S by nlinarith),
      Nat.mul_le_mul_right (S * S) (show 1 ≤ S by omega)]
  have s' : S ≤ S * S := by nlinarith
  have s'' : b * S ≤ S * S := Nat.mul_le_mul_right S h1
  have natDegreeLeIffCoeffEqZeroCoeffEq : Differentiable ℝ T := fun t => differentiableAtInProof submoduleMatrix_46 (smoothIdeal hL) (coeffIdentityUniv fun j => idealIff_5.1 (hT j)) trivial
  have pYImpl : AddSubmonoidNormedAddCommGroup (idealInProof_7 (isRelPrimeBind e (submoduleInProof_190 I))) b fun x (w : Fin n × N) => Y q w.2 (x ∘ fun j => e (w.1, j)) :=
    coeffIdentityUniv fun w => coeffIdentityUniv fun j => idealGt_2 e w.1 (hY q w.2 j)
  let π : ((κ ⊕ Fin n × N × Λ → ℝ) × PUnit) →L[ℝ] κ → ℝ :=
    (ContinuousLinearMap.pi fun i => .proj (Sum.inl i)).comp (.fst ℝ _ _)
  let σ : ((κ ⊕ Fin n × N × Λ → ℝ) × PUnit) →L[ℝ] Fin n × N → Λ → ℝ :=
    (ContinuousLinearMap.pi fun w => .pi fun l => .proj (Sum.inr (w.1, w.2, l))).comp (.fst ℝ _ _)
  let g : (Fin n × N → B → ℂ) → Fin n × N × ν → ℂ := fun β w => f q w.2.2 (β (w.1, w.2.1))
  refine (z1Impl.trans (Finset.card_image_of_injective Z (f := fun x => ((Sum.elim x fun w => t x (w.1, w.2.1) w.2.2, ⟨⟩) :
    (κ ⊕ Fin n × N × Λ → ℝ) × PUnit)) fun _ _ e => congrArg π e).ge).trans ((logLeFinrank ?_ _
      (fun y => (F (π y, g fun w => T (σ y w)), (fun w => T (σ y w)) - fun w => Y q w.2 (π y ∘ fun j => e (w.1, j))))
      (continuousLinearMapInlGt (fun l => ?_) fun l => ?_) _ (Finset.forall_mem_image.2 fun x hx => ?_)).trans ?_)
  · have := Nat.mul_le_mul h3 (Nat.mul_le_mul (hN.trans h1) (hΛ.trans h1))
    simp only [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, finrank_zero_of_subsingleton]
    omega
  · refine .mono (show b * S ≤ 2 ^ S by omega) (addSubmonoidGt_2 (C := C) (f := fun y : κ ⊕ Fin n × N × Λ → ℝ => l (F (y ∘ .inl,
      g fun w => T (y ∘ fun l => .inr (w.1, w.2, l))))) (addSubmonoidGt_7 (C := (idealInProof_7 (isRelPrimeBind e (submoduleInProof_190 I))).ext _) (D := C)
        (fun y : κ ⊕ Fin n × N × Λ → ℝ => (y ∘ .inl, g fun w => T (y ∘ fun l => .inr (w.1, w.2, l)))) b (fun _ _ => ⟨trivial, trivial⟩) ?_ (f1 l)))
    rintro _ (⟨u, hu, rfl⟩ | ⟨l, rfl⟩)
    · exact .mono (show 1 ≤ b by omega) (m1 (.gen hu))
    · exact coeffIdentityUniv (fun w : Fin n × N × ν => prodEqMul (w.1, w.2.1) (hf q w.2.2).1) l
  · exact .mono (show b ≤ 2 ^ S by omega) (.congr (fun y _ => (map_sub l _ _).trans (sub_eq_add_neg _ _))
      (.add (addSubmonoidGt_2 (coeffIdentityUniv (fun w : Fin n × N => coeffIdentityUniv fun j => prodEqMul w (hT j)) l)) (addSubmonoidGt_2 (m1 (pYImpl (-l))))))
  · have e1 : (fun w => T (t x w)) = fun w : Fin n × N => Y q w.2 (x ∘ fun j => e (w.1, j)) := funext (ht x hx)
    have e2 : (fun x => F (x, g fun w => Y q w.2 (x ∘ fun j => e (w.1, j)))) =ᶠ[𝓝 x]
        fun x => F (x, fun w : Fin n × N × ν => Φ w.2 (x ∘ fun j => e (w.1, j), q)) :=
      (z2Impl x hx).1.mono fun y hy => congrArg (fun u => F (y, u)) (funext fun w => ((hy w.1 q0 w.2.1).2 w.2.2).symm)
    refine ⟨⟨hU _, trivial⟩, Prod.ext ((congrArg (fun u => F (x, g u)) e1).trans (e2.self_of_nhds.trans (z2Impl x hx).2.1))
      (sub_eq_zero.2 e1), bijectiveInProof_3 ?_ (evalIdentity_39 π σ (fun ζ a b => Prod.ext (funext ?_) rfl) (cF.differentiable one_ne_zero)
        (τ := fun s w => T (s w)) (u := fun x w => Y q w.2 (x ∘ fun j => e (w.1, j))) e1
        (differentiableAt_pi.2 fun w => DifferentiableAt.comp (g := f q w.2.2)
          (f := fun β : Fin n × N → B → ℂ => β (w.1, w.2.1)) _ ((hf q w.2.2).2 (t x (w.1, w.2.1))) (differentiableAt_apply _ _))
        (hasFDerivAt_pi.2 fun w => HasFDerivAt.comp (g := T) (f := fun s : Fin n × N → Λ → ℝ => s w) _
          (natDegreeLeIffCoeffEqZeroCoeffEq (t x w)).hasFDerivAt (hasFDerivAt_apply w _))
        (differentiableAtInProof submoduleMatrix_46 sc pYImpl trivial) (fun ξ k => funext fun w => (injective_iff_map_eq_zero _).1 (hOneMulVecIdentity (t x w)) (ξ w) (congrFun k w))
        (e2.fderiv_eq (𝕜 := ℝ) ▸ (z2Impl x hx).2.2))⟩
    · simp only [finrank_prod, finrank_pi_fintype, Complex.finrank_real_complex, finrank_self, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, finrank_zero_of_subsingleton, hB]
      ring
    · rintro (i | w)
      exacts [congrFun a i, congrFun (congrFun b (w.1, w.2.1)) w.2.2]
  · exact (ackBound_9 le_rfl (max_le le_rfl (by omega))).trans (addIdentity_15 (c + 1 + 1) 1 S).le

end MixedSiegelBounds.C.SubringCharZeroCondition_2
