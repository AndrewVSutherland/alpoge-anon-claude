import P.PadicFrobeniusMethod.SenTheory.Deep

set_option autoImplicit false
noncomputable section
namespace PureShimura.SenOperators.X
open Matrix Filter Topology
theorem fderivIdentity {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A] {κ : Type} [Fintype κ]
    [DecidableEq κ] {B : Matrix κ κ A} {r : ℝ} (tendstoGtAtTop : 0 ≤ r) (r1 : r < 1) (h : matrixInProof_2 r (B - 1)) : ∃ B', B * B' = 1 ∧ matrixInProof_2 1 B' := by
  have h' : matrixInProof_2 r (1 - B) := by simpa using existsCharZeroIsAlgClosed h
  have finrankEqSubmodule : ∀ n : ℕ, matrixInProof_2 (1 * r ^ n) ((1 - B) ^ n) := fun n => by
    induction n with
    | zero => simpa using ackMembership
    | succ n ih => rw [pow_succ, pow_succ, ← mul_assoc]; exact mul (by positivity) tendstoGtAtTop ih h'
  obtain ⟨L, t⟩ := mvPolynomialIffHyperfilter (fun n => ∑ i ∈ Finset.range n, (1 - B) ^ i) r1 fun n => by
    rw [Finset.sum_range_succ, add_sub_cancel_left]; exact finrankEqSubmodule n
  refine ⟨L, (sub_eq_zero.1 (detEqZero fun ε e => mono (matrixInProof_310 ((t.const_mul B).const_sub 1) (aMemIntermediateField (C := 1) tendstoGtAtTop r1)
    (.of_forall fun n => ?_)) e.le)).symm, matrixInProof_310 t tendsto_const_nhds (.of_forall fun n => mprInProof _ _ zero_le_one fun i _ =>
      mono (finrankEqSubmodule i) (by simpa using pow_le_one₀ tendstoGtAtTop r1.le))⟩
  have := mul_neg_geom_sum (1 - B) n
  rw [sub_sub_cancel] at this
  rw [this, sub_sub_cancel]; exact finrankEqSubmodule n
theorem intermediateFieldEqTrdeg : KerConditionCondition_3 := by
  intro subgroupInProof_127 HH HD subgroupInProof_24 p _ S ζ A c T N hN
  obtain ⟨N', hN', l', t⟩ := subgroupInProof_127 p S ζ A c T N hN
  obtain ⟨γ, hγ, c1, z0, smImpl⟩ := deep T hN' (ε := 1 / 2) (by norm_num)
  have hIBInProof := l' hγ
  have nN := (T.inlEqMvPolynomial N hN).1
  have cjImpl : ∀ g, ∀ h ∈ N ⊓ S.χ.ker, g⁻¹ * h * g ∈ N ⊓ S.χ.ker := fun g h hh => by
    simpa using (inferInstance : (N ⊓ S.χ.ker).Normal).conj_mem h hh g⁻¹
  have q0 := invPosOutLt (p := p)
  have q1Impl := succStepLt (p := p)
  have p0 : (0 : ℝ) < p := inv_pos.1 q0
  have ql : ∀ n : ℕ, (p : ℝ)⁻¹ ^ (n + 1) < 1 := fun n => pow_lt_one₀ q0.le q1Impl n.succ_ne_zero
  let F : Subring S.Λ :=
    { carrier := {x | S.subgroupRingAut (N ⊓ S.χ.ker) x}
      mul_mem' := fun a b g hg => by rw [map_mul, a g hg, b g hg]
      one_mem' := fun g _ => map_one _
      add_mem' := fun a b g hg => by rw [map_add, a g hg, b g hg]
      zero_mem' := fun g _ => map_zero _
      neg_mem' := fun a g hg => by rw [map_neg, a g hg] }
  have cl : IsClosed (F : Set S.Λ) := by
    have : (F : Set S.Λ) = ⋂ g ∈ N ⊓ S.χ.ker, {x | S.a g x = x} := by ext x; simp only [Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_eq (AddMonoidHomClass.isometry_of_norm (S.a g) (T.iso g)).continuous continuous_id
  have : CompleteSpace F := cl.completeSpace_coe
  have st : ∀ x ∈ F, (S.a γ : S.Λ →+* S.Λ) x ∈ F := fun x hx g hg => by
    show S.a g (S.a γ x) = S.a γ x
    conv_rhs => rw [← hx _ (cjImpl γ g hg)]
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul]; congr 2; group
  refine ⟨‖S.z γ‖⁻¹, fun κ _ _ ρ hc hm hr => ?_⟩
  have e4 : (p : ℝ)⁻¹ ^ 19 * ((p : ℝ) ^ 5) ^ 3 = (p : ℝ)⁻¹ ^ 4 := by
    rw [show (p : ℝ)⁻¹ ^ 19 * ((p : ℝ) ^ 5) ^ 3 = (p : ℝ)⁻¹ ^ 4 * ((p : ℝ)⁻¹ * p) ^ 15 by ring, inv_mul_cancel₀ p0.ne', one_pow, mul_one]
  have hPowEqFieldSimp_5 : (p : ℝ)⁻¹ ^ 20 * p = (p : ℝ)⁻¹ ^ 19 := by field_simp
  obtain ⟨B₁, b1Impl, b2Impl⟩ := HH p S ζ A c T κ ρ hc N hN _ hm (by positivity) (hPowEqFieldSimp_5 ▸ ql 18) hr
  rw [hPowEqFieldSimp_5] at b1Impl
  have castGtDistinct : ∀ (B : Matrix κ κ S.Λ), ∀ g ∈ N, ∀ g' ∈ N, S.up (ρ (g * g')) * B.map (S.a (g * g')) =
      S.up (ρ g) * (S.up (ρ g') * B.map (S.a g')).map (S.a g) := fun B g hg g' hg' => by
    simp only [endMulApply, mapMatrixIdentity_4, mulIdentity_360, hm.2 g hg g' hg', mulIdentity_140, Matrix.mul_assoc]
  have finrankEqProd : ∀ (B B' : Matrix κ κ S.Λ) (g : S.G) (ε : ℝ), 0 ≤ ε → B * B' = 1 → matrixInProof_2 1 B → matrixInProof_2 1 B' → matrixInProof_2 ε (ρ g - 1) →
      matrixInProof_2 ε (B.map (S.a g) - B) → matrixInProof_2 ε (B' * (S.up (ρ g) * B.map (S.a g)) - 1) := fun B B' g ε e a x y u v => by
    have := matrixInProof_431 e y (add (matrixInProof_379 e (galIdentity S u) (matrixInProof_499 T g x)) v)
    rwa [subIdentity_45, matrixEqOne_30, Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel, Matrix.mul_sub, mul_eq_one_comm.1 a] at this
  obtain ⟨B₁', i1Impl, i2Impl⟩ := fderivIdentity (by positivity) (ql 18) b1Impl
  have inlInr_6 : ∀ i j, (B₁' * (S.up (ρ γ) * B₁.map (S.a γ))) i j ∈ F := fun i j g hg => by
    have a : B₁'.map (S.a g) = B₁' * S.up (ρ g) := by
      calc _ = B₁' * (S.up (ρ g) * B₁.map (S.a g)) * B₁'.map (S.a g) := by rw [b2Impl g hg, mul_eq_one_comm.1 i1Impl, Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← endMulApply, i1Impl, matrixEqOne_37, Matrix.mul_one]
    have : (B₁' * (S.up (ρ γ) * B₁.map (S.a γ))).map (S.a g) = B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) := by
      rw [endMulApply, a, Matrix.mul_assoc, ← castGtDistinct B₁ g hg.1 γ hIBInProof, show g * γ = γ * (γ⁻¹ * g * γ) by group,
        castGtDistinct B₁ γ hIBInProof _ (cjImpl γ g hg).1, b2Impl _ (cjImpl γ g hg)]
    exact congrFun (congrFun this i) j
  have instIsUltrametricDistMatrix : matrixInProof_2 ((p : ℝ)⁻¹ ^ 19) (B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) - 1) :=
    finrankEqProd _ _ _ _ (by positivity) i1Impl (isOpenMemTarget (ql 18).le b1Impl) i2Impl (mono (hr γ hIBInProof) (pow_le_pow_of_le_one q0.le q1Impl.le (by norm_num))) (by
      have := intermediateFieldGt (matrixInProof_499 T γ b1Impl) b1Impl
      rwa [linearMapSubApply, matrixEqOne_37, sub_sub_sub_cancel_right] at this)
  have m1 : ∀ X : Matrix κ κ F, (X - 1).map F.subtype = X.map F.subtype - 1 := fun X => by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨B₂, U', d1, d2, d3, mulLePow⟩ := HD F ((S.a γ : S.Λ →+* S.Λ).restrict F F st) (p ^ 5) ((p : ℝ)⁻¹ ^ 19)
    (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).pos)) (by positivity)
    (lt_of_eq_of_lt e4 (ql 3)) (fun x => T.iso γ x) (fun x => by
      obtain ⟨x₀, y, a, b, d, e, f⟩ := (t γ hγ c1 x x.2).1
      refine ⟨⟨x₀, ?_⟩, ⟨y, a⟩, Subtype.ext b, Subtype.ext d, e, f⟩
      rw [eq_sub_of_add_eq d.symm]; exact F.sub_mem x.2 (F.sub_mem (st y a) a))
    κ (Matrix.of fun i j => ⟨_, inlInr_6 i j⟩) fun i j => by
      have := congrFun (congrFun (m1 (Matrix.of fun i j => ⟨_, inlInr_6 i j⟩)) i) j
      exact le_of_eq_of_le (congrArg (fun x : S.Λ => ‖x‖) this) (instIsUltrametricDistMatrix i j)
  rw [show (p : ℝ)⁻¹ ^ 19 * p ^ 5 = (p : ℝ)⁻¹ ^ 14 by field_simp] at d1 d2
  have hAlgebraMapEqHd : matrixInProof_2 ((p : ℝ)⁻¹ ^ 14) (B₂.map F.subtype - 1) := m1 B₂ ▸ d1
  have hDistGtInl : matrixInProof_2 ((p : ℝ)⁻¹ ^ 14) (U'.map F.subtype - 1) := m1 U' ▸ d2
  have hSubtypeIdentity_26 : B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) * (B₂.map F.subtype).map (S.a γ) = B₂.map F.subtype * U'.map F.subtype := by
    have := congrArg (fun X => X.map F.subtype) mulLePow
    simp only [Matrix.map_mul] at this
    exact this
  have fU : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → (U'.map F.subtype).map (S.a g) = U'.map F.subtype := fun g hg l => by
    ext i j; exact (t γ hγ c1 _ (U' i j).2).2.2 (congrArg Subtype.val (congrFun (congrFun d3 i) j)) g hg l
  have specInProof_3 : ∀ g ∈ N ⊓ S.χ.ker, (B₂.map F.subtype).map (S.a g) = B₂.map F.subtype := fun g hg => by ext i j; exact (B₂ i j).2 g hg
  generalize B₂.map F.subtype = D at *
  generalize U'.map F.subtype = U at *
  obtain ⟨D', j1Impl, j2Impl⟩ := fderivIdentity (by positivity) (ql 13) hAlgebraMapEqHd
  have powBoundInProof_14 : matrixInProof_2 1 (B₁ * D) := matrixInProof_431 zero_le_one (isOpenMemTarget (ql 18).le b1Impl) (isOpenMemTarget (ql 13).le hAlgebraMapEqHd)
  have hNBound_12 : matrixInProof_2 1 (D' * B₁') := matrixInProof_431 zero_le_one j2Impl i2Impl
  have iMemRules : B₁ * D * (D' * B₁') = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, j1Impl, Matrix.one_mul, i1Impl]
  have w1Impl : ∀ g ∈ N ⊓ S.χ.ker, S.up (ρ g) * (B₁ * D).map (S.a g) = B₁ * D := fun g hg => by
    rw [endMulApply, specInProof_3 g hg, ← Matrix.mul_assoc, b2Impl g hg]
  have w2Impl : S.up (ρ γ) * (B₁ * D).map (S.a γ) = B₁ * D * U := by
    rw [Matrix.mul_assoc B₁, ← hSubtypeIdentity_26, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i1Impl, Matrix.one_mul, endMulApply, Matrix.mul_assoc]
  generalize B₁ * D = B at *
  generalize D' * B₁' = B' at *
  have iB' := mul_eq_one_comm.1 iMemRules
  have fpImpl : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → ∀ k : ℕ, (U ^ k).map (S.a g) = U ^ k := fun g hg l k => by
    induction k with
    | zero => rw [pow_zero, matrixEqOne_37]
    | succ k ih => rw [pow_succ, endMulApply, ih, fU g hg l]
  have submoduleExpSym : ∀ k : ℕ, S.up (ρ (γ ^ k)) * B.map (S.a (γ ^ k)) = B * U ^ k ∧ matrixInProof_2 1 (U ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, hm.1, matrixEqOne_30, endInProof_12, Matrix.one_mul, Matrix.mul_one]; exact ⟨rfl, ackMembership⟩
    | succ k ih =>
      rw [pow_succ', castGtDistinct B γ hIBInProof _ (N.pow_mem hIBInProof k), ih.1, endMulApply, fpImpl γ hIBInProof le_rfl, ← Matrix.mul_assoc, w2Impl, pow_succ', Matrix.mul_assoc]
      exact ⟨rfl, matrixInProof_431 zero_le_one (isOpenMemTarget (ql 13).le hDistGtInl) ih.2⟩
  obtain ⟨⟨Θ, t1, t2⟩, t3Impl⟩ := subgroupInProof_24 p S κ U ((S.χ γ : ℤ_[p]) : ℚ_[p]) c T.odd
    (mono hDistGtInl (by simpa using pow_le_pow_of_le_one q0.le q1Impl.le (by norm_num : 1 ≤ 14))) (smImpl.trans_lt (by norm_num))
    (sub_ne_zero.1 (norm_pos_iff.1 z0))
  have ap : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, matrixInProof_2 ε (B' * (S.up (ρ g) * B.map (S.a g)) - U ^ k) ∧
      ‖((S.χ γ : ℤ_[p]) : ℚ_[p]) ^ k - (S.χ g : ℤ_[p])‖ ≤ ε := fun g hg l ε e => by
    obtain ⟨mulIdentity_60, ha, ha'⟩ := hc ε e
    obtain ⟨mulIdentity, hb, hb'⟩ := (T.inlEqMvPolynomial N hN).2.2.1 mulIdentity_60 ha
    obtain ⟨M, hM, hM1, hM2⟩ := algebraMapLocalization T B e hb
    obtain ⟨η, hValuePos_3, hη⟩ := (T.inlEqMvPolynomial M hM).2.2.2
    obtain ⟨k, hk⟩ := t3Impl _ (min ε η) l (lt_min e hValuePos_3)
    obtain ⟨g₁, h1, h2⟩ := hη (S.χ ((γ ^ k)⁻¹ * g)) (by
      have : (S.χ ((γ ^ k)⁻¹ * g)).1 - 1 = -(((S.χ γ ^ k)⁻¹).1 * ((S.χ γ).1 ^ k - (S.χ g).1)) := by
        rw [map_mul, map_inv, map_pow, mul_sub, ← Units.val_pow_eq_pow_val, Units.inv_mul, Units.val_mul, neg_sub]
      rw [this, norm_neg, norm_mul, PadicInt.norm_units, one_mul, PadicInt.norm_def]
      simpa using hk.trans (min_le_right _ _))
    have hHbIdentity_4 := (hb' (hM1 h1)).1
    have hDelIdentity := N.pow_mem hIBInProof k
    have hh : (γ ^ k)⁻¹ * g * g₁⁻¹ ∈ N ⊓ S.χ.ker := ⟨N.mul_mem (N.mul_mem (N.inv_mem hDelIdentity) hg) (N.inv_mem hHbIdentity_4), by
      show S.χ _ = 1
      rw [map_mul, ← h2, map_inv, mul_inv_cancel]⟩
    refine ⟨k, ?_, hk.trans (min_le_left _ _)⟩
    have x := finrankEqProd B B' g₁ ε e.le iMemRules powBoundInProof_14 hNBound_12 (ha' _ (hb' (hM1 h1)).2) (hM2 _ h1)
    have y : S.up (ρ g₁) * B.map (S.a g₁) = B * (B' * (S.up (ρ g₁) * B.map (S.a g₁))) := by
      rw [← Matrix.mul_assoc B, iMemRules, Matrix.one_mul]
    generalize B' * (S.up (ρ g₁) * B.map (S.a g₁)) = W at x y
    have := matrixInProof_431 e.le (submoduleExpSym k).2 (matrixInProof_499 T (γ ^ k) (matrixInProof_499 T ((γ ^ k)⁻¹ * g * g₁⁻¹) x))
    generalize hh' : (γ ^ k)⁻¹ * g * g₁⁻¹ = h at this hh
    have eg : g = γ ^ k * (h * g₁) := by rw [← hh']; group
    rw [eg, castGtDistinct B _ hDelIdentity _ (N.mul_mem hh.1 hHbIdentity_4), castGtDistinct B _ hh.1 _ hHbIdentity_4, y, endMulApply S h, ← Matrix.mul_assoc _ (B.map _), w1Impl h hh, endMulApply,
      ← Matrix.mul_assoc _ (B.map _), (submoduleExpSym k).1, Matrix.mul_assoc B, ← Matrix.mul_assoc B', iB', Matrix.one_mul]
    rwa [linearMapSubApply, linearMapSubApply, matrixEqOne_37, matrixEqOne_37, Matrix.mul_sub, Matrix.mul_one] at this
  obtain ⟨SubfieldExplicitInequalities, hc', lc⟩ := T.aevalIdentity_3 _ z0
  obtain ⟨M, hM, valueEqZero_22⟩ := (T.inlEqMvPolynomial N hN).2.2.1 SubfieldExplicitInequalities hc'
  refine ⟨B * Θ * B', ⟨B, B', (‖S.z γ‖ ^ 2)⁻¹, M, hM, iMemRules, fun g hg => ⟨fun i j k hk => ?_, ?_⟩⟩,
    matrixInProof_379 (by positivity) (matrixInProof_431 (by positivity) powBoundInProof_14 t1) hNBound_12⟩
  · rw [Matrix.mul_assoc]
    suffices h : (B' * (S.up (ρ g) * B.map (S.a g))).map (S.a k) = B' * (S.up (ρ g) * B.map (S.a g)) from
      congrFun (congrFun h i) j
    refine sub_eq_zero.1 (detEqZero fun ε e => ?_)
    obtain ⟨n, a, -⟩ := ap g (valueEqZero_22 hg).1 (lc g (valueEqZero_22 hg).2) ε e
    have := intermediateFieldGt (matrixInProof_499 T k a) a
    rwa [linearMapSubApply, fpImpl k (valueEqZero_22 hk).1 (lc k (valueEqZero_22 hk).2), sub_sub_sub_cancel_right] at this
  · have e : S.up (ρ g) * B.map (S.a g) * B' - 1 - S.z g • (B * Θ * B') =
        B * (B' * (S.up (ρ g) * B.map (S.a g)) - 1 - S.z g • Θ) * B' := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, iMemRules, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        Matrix.one_mul]
    rw [e]
    refine matrixInProof_379 (by positivity) (matrixInProof_431 (by positivity) powBoundInProof_14 ?_) hNBound_12
    rcases (norm_nonneg (S.z g)).eq_or_lt with z | z
    · have z' : S.z g = 0 := norm_eq_zero.1 z.symm
      have : S.χ g = 1 := Units.ext (Subtype.ext (sub_eq_zero.1 z'))
      rw [w1Impl g ⟨(valueEqZero_22 hg).1, this⟩, iB', z']
      simpa using aevalIff (le_refl (0 : ℝ))
    obtain ⟨n, a, b⟩ := ap g (valueEqZero_22 hg).1 (lc g (valueEqZero_22 hg).2) (‖S.z g‖ ^ 2) (by positivity)
    have z1Impl := (normIdentity_30 S g).2
    have i1Impl : 1 ≤ ‖S.z γ‖⁻¹ := (one_le_inv₀ z0).2 (normIdentity_30 S γ).2
    have x : ‖((S.χ γ : ℤ_[p]) : ℚ_[p]) ^ n - 1‖ ≤ ‖S.z g‖ := by
      rw [← sub_add_sub_cancel _ ((S.χ g : ℤ_[p]) : ℚ_[p])]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b.trans (by nlinarith)) le_rfl)
    have := add (add (mono a (s := (‖S.z γ‖ ^ 2)⁻¹ * ‖S.z g‖ ^ 2) (le_mul_of_one_le_left (by positivity) (by
        rw [← inv_pow]; exact one_le_pow₀ i1Impl)))
      (mono (t2 n) (by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity))))
      (mono (coeSmulMapSmulEq b t1) (by
        rw [mul_comm, ← inv_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ i1Impl two_ne_zero) (by positivity)))
    convert this using 1
    simp only [SubringGenEvalCanData.z, sub_smul]; abel
end PureShimura.SenOperators.X
