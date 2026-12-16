import P.TranscendenceValuations.AckermannDegreeBounds.BindPre
set_option autoImplicit false

namespace UniformBoundedness.ModelEmbZetaZetaData
open MvPolynomial IntermediateField Filter ValuationHeightToolkit FunctionFieldHeights
noncomputable section
variable {σ : UltrafilterTendstoAtTopRepData}

theorem xNeZeroIsHomogeneousXNotMem_2 {D : CardSubMembershipCondition σ} (c : D.SubgroupIndexCondition) (j) : X j ∉ D.I := fun h => X_ne_zero j (c.1 _ h (isHomogeneous_X _ j))
theorem evalIdentity_429 {D : CardSubMembershipCondition σ} (c : D.SubgroupIndexCondition) (j) {G : subringInProof_4 D.M σ.Q} {e : ℕ} (g : G.IsHomogeneous e) (n : G ∉ D.I) :
    ∃ x ∈ D.P, x j = 1 ∧ eval x G ≠ 0 := by
  obtain ⟨x, hx, z⟩ := D.dense _ _ (g.mul (isHomogeneous_X _ j)) fun m => (D.prime.mem_or_mem m).elim n (xNeZeroIsHomogeneousXNotMem_2 c j)
  rw [map_mul, eval_X, mul_ne_zero_iff] at z
  exact ⟨_, (oneIdentity_197 _ hx z.2).1, (oneIdentity_197 _ hx z.2).2, (aevalIdentity_156 g _ x).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero z.2)) z.1)⟩
theorem singleMembership_8 (D : CardSubMembershipCondition σ) (c : D.SubgroupIndexCondition) (n : ℕ) :
    ∃ D' : CardSubMembershipCondition σ, D'.SubgroupIndexCondition ∧ D'.M = D.M ∧ ∀ j : Fin (D'.M + 1), j.1 < n → Pi.single j 1 ∈ D'.P := by
  induction n with
  | zero => exact ⟨D, c, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨D', c, m, ih⟩ := ih
    by_cases l : n < D'.M + 1
    swap
    · exact ⟨D', c, m, fun j _ => ih j (by omega)⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin (D'.M + 1), j.1 = n := ⟨⟨n, l⟩, rfl⟩
    obtain ⟨p, hp, p1, -⟩ := evalIdentity_429 c j (isHomogeneous_X _ j) (xNeZeroIsHomogeneousXNotMem_2 c j)
    obtain ⟨s, hs⟩ : ∃ s : (Fin (D'.M + 1) → σ.Q) → Fin (D'.M + 1) → subringInProof_4 D'.M σ.Q, ∀ v l, s v l = X l + C (v l) * X j := ⟨_, fun _ _ => rfl⟩
    have s1 : ∀ v l, (s v l).IsHomogeneous 1 := fun v l => hs v l ▸ (isHomogeneous_X _ l).add ((isHomogeneous_X _ j).C_mul _)
    have s2 : ∀ v l, v j = 0 → bind₁ (s (-v)) (s v l) = X l := fun v l e => by simp [hs, e]
    have s3Impl : ∀ (v x : Fin (D'.M + 1) → σ.Q) l, matrixInProof_44 (s v) x l = x l + v l * x j := fun v x l => by simp [matrixInProof_44, hs]
    obtain ⟨v, hvImpl⟩ : ∃ v, v = Function.update p j 0 := ⟨_, rfl⟩
    have v0 : v j = 0 := by simp [hvImpl]
    have r : ∀ l, SubmoduleMatrixCondition (v l) := fun l => by
      rw [hvImpl, Function.update_apply]
      split_ifs
      exacts [by simpa using monoMapRatCast 0, hp.2.2.1 l]
    obtain ⟨h, a, -⟩ := natDegreeNeEval D' (s v) (s (-v)) (s1 _) (s1 _) (fun l => s2 v l v0) (fun l => by simpa using s2 (-v) l (by simp [v0]))
      (fun x k l => s3Impl v x l ▸ singleInProof_10 (k l) (filterUpwardsCastMul (r l) (k j))) fun x k l => s3Impl (-v) x l ▸ singleInProof_10 (k l) (filterUpwardsCastMul (matrixMatrixMembership (r l)) (k j))
    refine ⟨h.existsMvPolynomialIdeal, h.tendstoGtCompletion c, m, fun (i : Fin (D'.M + 1)) hi => h.zModIff (x := Pi.single i 1) ?_⟩
    rw [a]
    rcases eq_or_ne i j with rfl | e
    · refine Set.mem_of_eq_of_mem (funext fun l => ?_) hp
      rcases eq_or_ne l i with rfl | e
      · simp [s3Impl, v0, p1]
      · simp [s3Impl, hvImpl, e]
    · refine Set.mem_of_eq_of_mem (funext fun l => ?_) (ih i (by have := Fin.val_ne_of_ne e; omega))
      simp [s3Impl, e.symm]
def frameInProof (D : CardSubMembershipCondition σ) : Prop := D.SubgroupIndexCondition ∧ 1 ∈ D.P ∧ ∀ j, Pi.single j 1 ∈ D.P
theorem frameNotMem (D : CardSubMembershipCondition σ) (c : D.SubgroupIndexCondition) : ∃ D' : CardSubMembershipCondition σ, frameInProof D' ∧ D'.F 0 ∉ D'.I := by
  obtain ⟨D, c, m, e⟩ := singleMembership_8 D c (D.M + 1)
  replace e := fun j => e j (m ▸ j.2)
  have := D.prime
  obtain ⟨p, hp, z⟩ := D.dense (∏ j, X j) _ (IsHomogeneous.prod _ _ _ fun j _ => isHomogeneous_X _ j) fun m =>
    let ⟨j, _, m⟩ := Ideal.IsPrime.prod_mem_iff.1 m; xNeZeroIsHomogeneousXNotMem_2 c j m
  replace z : ∀ j, p j ≠ 0 := by simpa [Finset.prod_eq_zero_iff] using z
  obtain ⟨j, hj⟩ := Function.ne_iff.1 fun k => hp.1 (D.nd p hp.2.1 k)
  obtain ⟨t, t0, tt⟩ : ∃ t : Fin (D.M + 1) → Fin (D.M + 1), t 0 = j ∧ ∀ l, t (t l) = l :=
    ⟨Equiv.swap 0 j, Equiv.swap_apply_left _ _, Equiv.swap_apply_self _ _⟩
  obtain ⟨s, hs⟩ : ∃ s : (Fin (D.M + 1) → σ.Q) → Fin (D.M + 1) → subringInProof_4 D.M σ.Q, ∀ v l, s v l = C (v l) * X (t l) := ⟨_, fun _ _ => rfl⟩
  have s1 : ∀ v l, (s v l).IsHomogeneous 1 := fun v l => hs v l ▸ (isHomogeneous_X _ _).C_mul _
  have s2 : ∀ v w l, v l * w (t l) = 1 → bind₁ (s w) (s v l) = X l := fun v w l e => by
    rw [hs, map_mul, bind₁_C_right, bind₁_X_right, hs, tt, ← mul_assoc, ← map_mul, e, map_one, one_mul]
  have s3Impl : ∀ (v x : Fin (D.M + 1) → σ.Q) l, matrixInProof_44 (s v) x l = v l * x (t l) := fun v x l => by simp [matrixInProof_44, hs]
  obtain ⟨h, a, b⟩ := natDegreeNeEval D (s p) (s fun l => (p (t l))⁻¹) (s1 _) (s1 _) (fun l => s2 _ _ l (by rw [tt, mul_inv_cancel₀ (z l)]))
    (fun l => s2 _ _ l (inv_mul_cancel₀ (z _))) (fun x k l => s3Impl _ x l ▸ filterUpwardsCastMul (hp.2.2.1 l) (k _))
    fun x k l => s3Impl _ x l ▸ filterUpwardsCastMul (filterUpwardsCastInv (hp.2.2.1 _)) (k _)
  refine ⟨h.existsMvPolynomialIdeal, ⟨h.tendstoGtCompletion c, h.zModIff (x := 1) ?_, fun i : Fin (D.M + 1) => h.zModIff (x := Pi.single i 1) ?_⟩, fun k => ?_⟩
  · rw [a]
    exact (funext fun l => by simp [s3Impl] : p = matrixInProof_44 (s p) 1) ▸ hp
  · rw [a]
    refine Set.mem_of_eq_of_mem (funext fun l => ?_) (matrixMatrixMembershipMem _ (e (t i)) (z (t i)) (hp.2.2.1 _))
    rcases eq_or_ne l (t i) with rfl | n
    · simp [s3Impl, tt]
    · have : t l ≠ i := fun y => n (by rw [← y, tt])
      simp [s3Impl, n, this]
  · have := (congrFun (h.centerInvariant hp.2.1) 0).symm.trans (h.aevalEqZero_63 hp.2.1 _ k)
    rw [b, Pi.smul_apply, s3Impl, t0] at this
    exact mul_ne_zero h.c0 (mul_ne_zero (inv_ne_zero (z _)) hj) this
def S (D : CardSubMembershipCondition σ) : Set σ.Q := {u | ∃ x, (x ∈ D.P ∧ x 0 = 1) ∧ ∃ j, x j = u}
theorem subIffFrame (differentiableOnGtEval : IntermediateFieldCountableCondition) (D : CardSubMembershipCondition σ) (c : D.SubgroupIndexCondition) : ∃ D' : CardSubMembershipCondition σ, frameInProof D' ∧ logDet (adjoin ℚ (S D')) D'.I D'.F := by
  obtain ⟨D, ⟨c, e⟩, n⟩ := frameNotMem D c
  obtain ⟨a, F, a0, hF, d⟩ := differentiableOnGtEval ℚ σ.Q (adjoin ℚ (S D)) D.M D.δ D.I D.F {x | (x ∈ D.P ∧ x 0 = 1) ∧ eNNRealIdentity D.F x 0 ≠ 0} D.prime D.hom
    (isHomogeneousInProof _) D.nd (fun G e g m => by
      obtain ⟨x, hx, x0, z⟩ := evalIdentity_429 c 0 (g.mul (isHomogeneousInProof _ 0)) fun k => (D.prime.mem_or_mem k).elim m n
      rw [map_mul, mul_ne_zero_iff] at z
      exact ⟨x, ⟨⟨hx, x0⟩, z.2⟩, z.1⟩) fun x ⟨hx, z⟩ => ⟨hx.1.2.1, fun j => subset_adjoin _ _ ⟨x, hx, j, rfl⟩, by
      obtain ⟨a, ha⟩ := D.adjoinLeSubmodule x hx.1
      have a0 : a ≠ 0 := fun k => ha.1 (by rw [k, zero_smul])
      have z : (a • eNNRealIdentity D.F x) 0 ≠ 0 := mul_ne_zero a0 z
      exact ⟨_, mul_ne_zero (inv_ne_zero z) a0, fun j => subset_adjoin _ _ ⟨_, oneIdentity_197 _ ha z, j, (mul_assoc _ _ _).symm⟩⟩⟩
  have i : ∀ x : Fin (D.M + 1) → σ.Q, matrixInProof_44 (R := σ.Q) X x = x := fun x => funext (aeval_X x)
  let h : SubringIsHomogeneousBindBindData D := ⟨X, X, F, isHomogeneous_X _, isHomogeneous_X _, bind₁_X_right _, bind₁_X_right _, fun x k => (i x).symm ▸ k,
    fun x k => (i x).symm ▸ k, D.I, fun G => by simp, fun j => (hF j).1, a, a0, fun j => by simpa using (hF j).2⟩
  have p : h.pre.P = D.P := Set.ext fun x => ⟨fun k => i x ▸ h.matrixMembership_42 k, fun k => i x ▸ h.matrixMemPre k⟩
  have q : S h.existsMvPolynomialIdeal = S D := Set.ext fun u => exists_congr fun x => and_congr_left' (and_congr_left' (Set.ext_iff.1 p x))
  exact ⟨h.existsMvPolynomialIdeal, ⟨h.tendstoGtCompletion c, p.ge e.1, fun j => p.ge (e.2 j)⟩, q ▸ d⟩
theorem existsIntermediateFieldLogDet {M : ℕ} {k Q : Type} [Field k] [Field Q] [Algebra k Q] {E : IntermediateField k Q} {I : Ideal (subringInProof_4 M Q)}
    {F : Fin (M + 1) → subringInProof_4 M Q} (h : logDet E I F) : ∃ T : Finset Q, (∀ a ∈ T, a ∈ E) ∧ ∀ E' : IntermediateField k Q, (∀ a ∈ T, a ∈ E') → logDet E' I F := by
  classical
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := subringInProof_4 M Q) (MvPolynomial.map (algebraMap E Q) ''
    (I.comap (MvPolynomial.map (algebraMap E Q)) : Set (subringInProof_4 M E)))).1 (IsNoetherian.noetherian _)
  replace s2 : I = Submodule.span (subringInProof_4 M Q) s := h.2.symm.trans s2
  refine ⟨s.biUnion coeffs ∪ Finset.univ.biUnion fun j => (F j).coeffs, fun a ha => ?_, fun E' e => ⟨fun j α => ?_,
    le_antisymm Ideal.map_comap_le (s2.trans_le (Submodule.span_le.2 fun p hp => ?_))⟩⟩
  · rcases Finset.mem_union.1 ha with ha | ha <;> obtain ⟨p, hp, ha⟩ := Finset.mem_biUnion.1 ha <;>
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
    · obtain ⟨q, -, rfl⟩ := s1 hp
      rw [coeff_map]; exact (q.coeff α).2
    · exact h.1 p α
  · by_cases z : (F j).coeff α = 0
    · rw [z]; exact zero_mem _
    · exact e _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, mem_coeffs_iff.2 ⟨α, mem_support_iff.2 z, rfl⟩⟩))
  · obtain ⟨q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap E' Q) (x := p)).2 fun a ha =>
      ⟨⟨a, e a (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, hp, ha⟩))⟩, rfl⟩
    exact Ideal.mem_map_of_mem _ (s2.ge (Submodule.subset_span hp))
theorem factorialBound (D : CardSubMembershipCondition σ) (c : D.SubgroupIndexCondition) : ∃ x, (x ∈ D.P ∧ x 0 = 1) ∧ Tendsto (fun i => affineHeightImpl (residueEqZero x i)) σ.U atTop := by
  have m : 0 < D.M := by
    have := D.dim.ge.trans ((trdeg_le_of_surjective _ (Ideal.Quotient.mkₐ_surjective σ.Q D.I)).trans_eq trdeg_of_isDomain)
    rw [Cardinal.lift_id, Cardinal.mk_fin, Nat.cast_le] at this
    have := D.pos
    omega
  obtain ⟨j, j0Impl⟩ : ∃ j : Fin (D.M + 1), j ≠ 0 := ⟨Fin.last _, fun e => m.ne' (congrArg Fin.val e)⟩
  obtain ⟨V, hV⟩ := existsIsNoetherianNoetherian D.I
  have := D.prime
  obtain ⟨z, hz⟩ := σ.wittVector_3 (fun n i (z : Fin (D.M + 1) → AlgebraicClosureCarrier) => (z 0 = 1 ∧ z ∈ V i ∧ (∀ l, ∃ q : ℚ, z l = q) ∧
    ∃ (m n : ℕ) (c : AlgebraicClosureCarrier), m < n ∧ (eNNRealIdentity (D.f i))^[n] z = c • (eNNRealIdentity (D.f i))^[m] z) ∧ (n : ℝ) ≤ affineHeightImpl z)
    (fun n n' i z l h => ⟨h.1, (Nat.cast_le.2 l).trans h.2⟩) fun n => by
      have l : ∀ a : σ.Q, (X j - C a * X 0 : subringInProof_4 D.M σ.Q).IsHomogeneous 1 := fun a =>
        (isHomogeneous_X _ j).sub ((isHomogeneous_X _ 0).C_mul a)
      obtain ⟨x, hx, x0, e⟩ := evalIdentity_429 c 0 (IsHomogeneous.prod (affineHeightBound_3 n).toFinset _ _ fun a _ => l (algebraMap AlgebraicClosureCarrier σ.Q a)) fun k => by
        obtain ⟨a, -, k⟩ := Ideal.IsPrime.prod_mem_iff.1 k
        simpa [j0Impl.symm] using congrArg (eval (Pi.single j 1)) (c.1 _ k (l _))
      rw [map_prod, Finset.prod_ne_zero_iff] at e
      have e' : ∀ᶠ i in σ.U, ∀ a ∈ (affineHeightBound_3 n).toFinset, ¬ σ.rep (x j) i = a := (eventually_all_finset _).2 fun a ha =>
        Ultrafilter.eventually_not.2 fun k => e a ha (by
          have : x j = algebraMap AlgebraicClosureCarrier σ.Q a := σ.repIff_2.2 ((k.and (σ.repEqC a)).mono fun _ k => k.1.trans k.2.symm)
          simp [x0, this])
      filter_upwards [e', σ.repEqOne, (hV x).1 hx.2.1, eventually_all.2 hx.2.2.1, hx.2.2.2] with i e1 e2 e3Impl e4 e5
      have e6 : residueEqZero x i 0 = 1 := by rw [residueEqZero, x0, e2]
      refine ⟨residueEqZero x i, ⟨e6, e3Impl, e4, e5⟩, le_of_not_ge fun k => e1 _ ((Set.Finite.mem_toFinset _).2 ⟨e4 j, ?_⟩) rfl⟩
      have e7Impl : ![1, σ.rep (x j) i] = residueEqZero x i ∘ ![0, j] := funext (Fin.forall_fin_two.2 ⟨e6.symm, rfl⟩)
      exact (congrArg affineHeightImpl e7Impl).trans_le ((affineHeightBound (residueEqZero x i) ![0, j]).trans k)
  obtain ⟨x, hx⟩ := existsEventuallyAllMono z
  have k := fun n => ((hz n).and hx).mono fun i h => (congrArg (fun z => (z 0 = 1 ∧ z ∈ V i ∧ (∀ l, ∃ q : ℚ, z l = q) ∧
    ∃ (m n : ℕ) (c : AlgebraicClosureCarrier), m < n ∧ (eNNRealIdentity (D.f i))^[n] z = c • (eNNRealIdentity (D.f i))^[m] z) ∧ (n : ℝ) ≤ affineHeightImpl z) h.2).mpr h.1
  have x0 : x 0 = 1 := σ.repIff_2.2 (((k 0).and σ.repEqOne).mono fun _ h => h.1.1.1.trans h.2.symm)
  exact ⟨x, ⟨⟨fun e => one_ne_zero (x0.symm.trans (congrFun e 0)), (hV x).2 ((k 0).mono fun _ h => h.1.2.1),
    fun l => (k 0).mono fun _ h => h.1.2.2.1 l, (k 0).mono fun _ h => h.1.2.2.2⟩, x0⟩,
    tendsto_atTop.2 fun r => (k ⌈r⌉₊).mono fun _ h => (Nat.le_ceil r).trans h.2⟩

theorem vEqZero (differentiableOnGtEval : IntermediateFieldCountableCondition) : MatrixIsHomogeneousCondition := fun σ D c => by
  obtain ⟨D, ⟨c, e⟩, d⟩ := subIffFrame differentiableOnGtEval D c
  obtain ⟨T, t1, t2⟩ := existsIntermediateFieldLogDet d
  obtain ⟨x, hx, t⟩ := factorialBound D c
  choose W w1Impl w2Impl using fun a : T => exists_finset_of_mem_adjoin (t1 a.1 a.2)
  choose z z1Impl l z2Impl using fun q : Σ a : T, W a => w1Impl q.1 q.2.2
  let g := Fintype.equivFin (Option (Σ a : T, W a))
  obtain ⟨y, y1Impl, y2, hRLeY⟩ : ∃ y : Fin _ → Fin (D.M + 1) → σ.Q, (∀ i, y i ∈ D.P ∧ y i 0 = 1) ∧ y (g none) = x ∧ ∀ q, y (g (some q)) = z q :=
    ⟨fun i => (g.symm i).elim x z, fun i => by
      beta_reduce
      cases g.symm i
      exacts [hx, z1Impl _], by simp, fun q => by simp⟩
  let σ' : UltrafilterTendstoAtTopRepData := ⟨σ.I, σ.U, fun i => affineHeightImpl (residueEqZero y.uncurry i), tendsto_atTop_mono (fun i => by
    rw [← y2]; exact affineHeightBound (residueEqZero y.uncurry i) fun j => (g none, j)) t⟩
  have d : logDet (adjoin ℚ (Set.range y.uncurry)) D.I D.F := t2 _ fun a ha => adjoin.mono ℚ _ (Set.range y.uncurry) (fun u hu =>
    ⟨(g (some ⟨⟨a, ha⟩, u, hu⟩), l ⟨⟨a, ha⟩, u, hu⟩), (congrFun (hRLeY _) _).trans (z2Impl _)⟩) (w2Impl ⟨a, ha⟩)
  exact ⟨σ', ⟨{
    M := D.M, δ := D.δ, two := D.two, f := D.f, isHomogeneousInProof_7 := D.isHomogeneousInProof_7, F := D.F, lim := D.lim, I := D.I, prime := D.prime, hom := D.hom
    maps := D.maps, nd := D.nd, κ := D.κ, pos := D.pos, dim := D.dim, adjoinLeSubmodule := D.adjoinLeSubmodule, dense := D.dense, tendstoGtCompletion := c, frame := e
    s := _, y := y, mem := y1Impl, one := σ'.oneIdentity_32, differentiableOnGtEval := d }⟩⟩

end
end UniformBoundedness.ModelEmbZetaZetaData
