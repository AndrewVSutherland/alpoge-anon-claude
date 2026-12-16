import P.MixedShimuraVarieties.MixedCaseAssembly.Germ

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

theorem smulApplySmulEqMulEq_7 {κ : Type} {x y : κ → ℂ} (h : IdealIndRenameBindData x y) (c k : κ) : y k / y c = x k / x c := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hs]
theorem parNeZero {κ : Type} {x y : κ → ℂ} (h : IdealIndRenameBindData x y) {c : κ} (h0 : x c ≠ 0) : y c ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  exact mul_ne_zero hs h0
theorem invNeZeroDivEqInvMul_2 {A κ : Type} (θ : A → κ → ℂ) {c : κ} {a : A} (h0 : θ a c ≠ 0) : IdealIndRenameBindData (θ a) (F.totalDegreeEqAeval θ c a) :=
  ⟨_, inv_ne_zero h0, rationalPointSmul θ c a⟩
theorem submoduleSubmodule_2.zModIff {ι : Type} {K : Subfield ℂ} {f : (ι → ℂ) → ℂ} (h : submoduleSubmodule_2 K f) {x : ι → ℂ} (hx : ∀ i, x i ∈ K) : f x ∈ K := by
  obtain ⟨P, o, e⟩ := h
  rw [e, eval_eq]
  exact sum_mem fun m _ => mul_mem (o m) (prod_mem fun i _ => pow_mem (hx i) _)
theorem eMembership_12 {n : Type} [Fintype n] [DecidableEq n] {E : Subfield ℂ} {σ A B : Matrix n n ℂ} (h : σ * B = A)
    (hd : B.det ≠ 0) (hA : ∀ i j, A i j ∈ E) (hB : ∀ i j, B i j ∈ E) (i j : n) : σ i j ∈ E := by
  let A' : Matrix n n E := Matrix.of fun i j => ⟨A i j, hA i j⟩
  let B' : Matrix n n E := Matrix.of fun i j => ⟨B i j, hB i j⟩
  have eA : E.subtype.mapMatrix A' = A := rfl
  have eB : E.subtype.mapMatrix B' = B := rfl
  have d' : B'.det ≠ 0 := fun e => hd (by rw [← eB, ← RingHom.map_det, e, map_zero])
  have e1 : B * E.subtype.mapMatrix B'⁻¹ = 1 := by rw [← eB, ← map_mul, mul_nonsing_inv _ (Ne.isUnit d'), map_one]
  have : σ = E.subtype.mapMatrix (A' * B'⁻¹) := by rw [map_mul, eA, ← h, Matrix.mul_assoc, e1, Matrix.mul_one]
  rw [this]; exact ((A' * B'⁻¹) i j).2
theorem submoduleSubmoduleContainsSpecial {M n ω : ℕ} {𝒥 : MatrixCoeffCarrier g r M} (K : Subfield ℂ) (ε : Bool) (i j : Fin (g + r)) :
    submoduleSubmodule_2 K fun x : ContainsSpecialLinearImpl 𝒥 n ω → ℂ => natDegreeNeEval x ε i j := (submoduleSubmodule_2.existsArithmeticAbelianHeights _).add (submoduleSubmodule_2.mprInProof _ fun _ => (submoduleSubmodule_2.existsArithmeticAbelianHeights _).mul (submoduleSubmodule_2.existsArithmeticAbelianHeights _))
theorem andCongr {G : ℕ} {α : matrixSymplecticGroup G ℚ} {𝔩 lieInProof_138 𝔨 lieComap : Lie G} (h : numberFieldHeight α 𝔩 lieInProof_138) (h' : numberFieldHeight α 𝔨 lieComap) : numberFieldHeight α (𝔩 ⊓ 𝔨) (lieInProof_138 ⊓ lieComap) :=
  fun A => and_congr (h A) (h' A)

theorem evalGtElim (k : ConjData) {M n ω : ℕ} {𝒥 : MatrixCoeffCarrier g r M} {x : ContainsSpecialLinearImpl 𝒥 n ω → ℂ}
    (tan : ∀ P, Over 𝒥.k₀ P → eval (fun k => x (inl k)) P = 0 → ∀ j,
      ∑ k, eval (fun k => x (inl k)) (pderiv k P) * Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) k = 0)
    (inv : ∀ j j', ∑ k, x (inr (inr (inr (j, k)))) * x (inr (inl (j', inr (inl k)))) = if j = j' then 1 else 0) :
    ∃ (KillKillData : Fin n → Derivation ℚ ℂ ℂ) (C : Subfield ℂ), (∀ t, t ∈ C ↔ ∀ j, KillKillData j t = 0) ∧ IsAlgClosed C ∧ 𝒥.k₀ ≤ C ∧
      (∀ j i, KillKillData j (x (inl (inl i))) = x (inr (inl (j, i)))) ∧ (∀ e, x (inl (inr e)) ∈ C) ∧
      LinearIndependent ℂ (fun j i => KillKillData j (x (inl (inl (inr (inl i)))))) ∧
      n ≤ sSupAlgebraicIndependent C (fun i => x (inl (inl (inr (inl i))))) ∧
      ∀ (y : ℂ) (Q : MvPolynomial (Option (elimAddCases g r M)) ℂ), Over F.AlgebraicNumbersImpl Q →
        eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) Q = 0 → ∀ j,
        eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (pderiv none Q) * KillKillData j y +
          ∑ i, eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (pderiv (some i) Q) *
            x (inr (inl (j, inr (inl i)))) = 0 := by
  choose KillKillData d1 d2 using fun j => k.extInProof_83.1 _ 𝒥.k₀ _ _ fun P o h => tan P o h j
  obtain ⟨C, c1, c2, c3Impl, ofNatCond⟩ := k.extInProof_83.2 n KillKillData
  have d3 : ∀ j i, KillKillData j (x (inl (inl i))) = x (inr (inl (j, i))) := fun j i => d2 j (inl i)
  have li : LinearIndependent ℂ (fun j i => KillKillData j (x (inl (inl (inr (inl i)))))) :=
    lamIdentity_16.2 ⟨fun j i => x (inr (inr (inr (j, i)))), fun j j' => by simp only [d3]; exact inv j j'⟩
  refine ⟨KillKillData, C, c1, c2, fun t ht => (c1 t).2 fun j => d1 j t ht, d3, fun e => (c1 _).2 fun j => d2 j (inr e), li,
    ofNatCond _ _ li, fun y Q o h j => ?_⟩
  have := c3Impl _ Q (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (o.mono (algebraicClosureLeMvPolynomial C)) j
  rw [h, map_zero, Fintype.sum_option] at this
  simp only [Option.elim_none, Option.elim_some, d3] at this
  exact this.symm

set_option maxHeartbeats 800000 in
theorem monoDepGt_6 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) (clsCondition_8 : ClsCondition_2) (tendstoGtAtTop_22 : ValuationConditionSubfieldCondition) (idealIdentity : LieMvPolynomialCondition_2) : IntermediateFieldDisjointCondition := by
  intro g
  refine PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (b.extInProof_13 g) (PrimesPminLogPminData.depGt (b.conjInProof_13 g) (PrimesPminLogPminData.depGt (b.conjInProof_33 g) (clsCondition_8 g)))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, al, pr, as⟩ r 𝔲 D 𝔮 𝒰 p z hu z0 hp
  obtain ⟨𝒮, hMulIdentity_540, hMulIdentity_542, mulIdentity_62⟩ := as r
  obtain ⟨S, S1, S2Impl, NumberFieldIndepConditionCondition⟩ := valueEqZero_467 𝔲
  have hs : D.Spec := (al r 𝔲 D).1
  have submoduleInProof_8 := b.extInProof_2 g r M c 𝒯 hg
  have fderivGt := b.conjInProof_4 g r M c 𝒯 hg
  obtain ⟨⟨finiteSet, hm⟩, hd⟩ := b.conjInProof_5 g r M c 𝒯 hg
  have pl := fun p : ℕ → Pt (g + r) => tendstoGtAtTop_22 g r M c 𝒯 hg F.AlgebraicNumbersImpl 𝒰 p inferInstance le_rfl
  have hAlgebraicNumbersIdentity_7 : ∀ 𝔲 (D : distLeAdd g r M 𝔲), ∀ T ∈ detEqUniv g r, D.aevalLeMul T = finrankLeMinpoly F.AlgebraicNumbersImpl (D.θ T) := fun 𝔲 D T hT =>
    (((fderivGt 𝔲 D).2.1 F.AlgebraicNumbersImpl).2.2 T hT).2.2.1 inferInstance
  have pc : ∀ γ ∈ subgroupInProof_5 g r M, ∀ T ∈ detEqUniv g r, IdealIndRenameBindData (co M T) (co M (arithmeticActionImpl γ.1 T)) := fun γ h => ((submoduleInProof_8.mem γ).1 h).2
  obtain ⟨𝒥, measurableSetInProof_35, ev⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun 𝒥 m => ∃ ω ∈ Set.Iic (minpolyIdentity 𝔮 (p 0)),
      ∃ T x, Germ D 𝔮 (p m) 𝒥.k₀ 𝒥 z ω S T x) hMulIdentity_540).1 (Eventually.of_forall fun m => by
    have := idealIdentity hg hs hu mulIdentity_62 S1 NumberFieldIndepConditionCondition (hp m).1
    rwa [(hp m).2, (hp 0).1.minpolyIdentityIdentity l (hp m).1] at this)
  obtain ⟨ω, -, ev⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic _)).1 ev
  obtain ⟨X, hT, valuationLtIsAlgebraic⟩ := existsFilter_4 (α := Pt (g + r) × (ContainsSpecialLinearImpl 𝒥 (z + Module.finrank ℚ 𝔲) ω → ℂ)) (P := fun y => y.1 ∈ detEqUniv g r)
    (Q := fun m y => Germ D 𝔮 (p m) 𝒥.k₀ 𝒥 z ω S y.1 y.2) (ev.mono fun m ⟨T, x, h⟩ => ⟨(T, x), h.adm.1, h⟩)
  obtain ⟨T, x, rfl⟩ : ∃ (T : ℕ → _) (x : ℕ → _), X = fun m => (T m, x m) := ⟨fun m => (X m).1, fun m => (X m).2, rfl⟩
  simp only at hT valuationLtIsAlgebraic
  clear ev
  have hExistsSingleMembership := 𝒥.logLeFinrank.2
  have nodeInProof : ∀ᶠ m in (𝒰 : Filter ℕ), (fun i => x m (inl (inl (inr (inl i))))) = F.totalDegreeEqAeval (co M) 𝒥.c₀ (T m) :=
    valuationLtIsAlgebraic.mono fun m h => funext fun i => h.val _
  have lc : ∀ᶠ m in (𝒰 : Filter ℕ), D.detLog F.AlgebraicNumbersImpl (T m) = D.detLog F.AlgebraicNumbersImpl (p m) ∧
      finrankLeMinpoly F.AlgebraicNumbersImpl (co M (T m)) ≤ z + Module.finrank ℚ 𝔲 := (valuationLtIsAlgebraic.and nodeInProof).mono fun m ⟨h, e⟩ => by
    obtain ⟨-, C, -, c2, -, -, -, -, dvdRflMk, -⟩ := evalGtElim k h.tan h.inv
    have n0 := (𝒥.op _ h.mem).2.1
    rw [e] at dvdRflMk
    have r1 := dvdRflMk.trans (csSupLeSubfieldLe k.hRK C n0)
    have r2 := ((k.hRK _ _ F.AlgebraicNumbersImpl _ _ (hm.ne _ (hT m)) (hm.ne _ (hT m))).2.2.2 C (algebraicClosureLeMvPolynomial C)).1
    have addBound := (((fderivGt 𝔲 D).2.1 F.AlgebraicNumbersImpl).2.2 _ (hT m)).2.1
    have sub : D.detLog F.AlgebraicNumbersImpl (T m) ⊆ D.detLog F.AlgebraicNumbersImpl (p m) := detLogIdentity (xMemDetLog _ _ _ _) h.loc
    have zMod_4 : D.aevalLeMul (T m) ≤ D.aevalLeMul (p m) := D.submoduleMatrixNoethLe G sub
    have hboundaryEq := hAlgebraicNumbersIdentity_7 _ D _ (hT m)
    have hideal := (hp m).2
    refine ⟨?_, by omega⟩
    by_contra hNeInProof
    have BinaryPolynomialImpl := (G.f.binaryPolynomial _ _ _ D.θ D.𝒯 D.model).2 (fderivGt 𝔲 D).1 F.AlgebraicNumbersImpl inferInstance
    have : D.aevalLeMul (T m) < D.aevalLeMul (p m) := ((G.f.submoduleMatrix_13 _ _ _ (D.noeth G)).2.2.2.2 _ (BinaryPolynomialImpl _ (hT m)).1).2 _ (BinaryPolynomialImpl _ (hp m).1.1).1
      (sub.ssubset_of_ne hNeInProof)
    omega
  obtain ⟨⟨ξ, hξ⟩, addBound_87⟩ := k.conjInProof_10 _ 𝒥.k₀ 𝒰 x 𝒥.logLeFinrank.1
  obtain ⟨KillKillData, C, c1, c2, c3Impl, ofNatCond, ofNatCond_2, dvdRflAlg, -, htFinrankBound⟩ := evalGtElim k (x := ξ) (fun P o h j =>
    ((submoduleSubmodule_2.mprInProof _ fun i => (submoduleSubmodule_2.ev (o.evalGt_2 i) fun _ => submoduleSubmodule_2.existsArithmeticAbelianHeights _).mul
      (f' := fun x => Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) i)
      (by cases i; exacts [submoduleSubmodule_2.existsArithmeticAbelianHeights _, submoduleSubmodule_2.const (zero_mem _)])).mvPolynomialIffHyperfilter hξ).2
      ((valuationLtIsAlgebraic.and (((submoduleSubmodule_2.ev o fun _ => submoduleSubmodule_2.existsArithmeticAbelianHeights _).mvPolynomialIffHyperfilter hξ).1 h)).mono fun m y => y.1.tan P o y.2 j))
    fun j j' => (((submoduleSubmodule_2.mprInProof _ fun _ => (submoduleSubmodule_2.existsArithmeticAbelianHeights _).mul (submoduleSubmodule_2.existsArithmeticAbelianHeights _)).eq (submoduleSubmodule_2.const (by
      split_ifs; exacts [one_mem _, zero_mem _])) hξ).2 (valuationLtIsAlgebraic.mono fun m y => y.inv j j'))
  obtain ⟨T₁, m1, e1, 𝔫, n1, n2Impl, toNNRealSubmodule, ⟨T₀, finsuppStrictBound, t0⟩, addLePow⟩ := hMulIdentity_542 𝒥 measurableSetInProof_35 _ (fun i => ξ (inl (inl i))) KillKillData C c1 c3Impl (by omega)
    (fun P o hP j => by
      simp only [ofNatCond]
      refine ((submoduleSubmodule_2.ev o (e := fun x => Sum.elim (fun i => x (inl (inl i))) fun i => x (inr (inl (j, i))))
        fun i => by cases i <;> exact submoduleSubmodule_2.existsArithmeticAbelianHeights _).mvPolynomialIffHyperfilter hξ).2 (valuationLtIsAlgebraic.mono fun m y => ?_)
      obtain ⟨Δ, y1Impl, y2⟩ := y.detNeEval j
      simp only [y.val, y2]
      exact hP _ y.mem Δ y1Impl) dvdRflAlg
  obtain ⟨oneMemPow, powBoundInProof, -⟩ := 𝒥.op _ m1
  have hAlgebraicNumbersIdentity_13 : OverEvalCondition F.AlgebraicNumbersImpl 𝒰 (fun m => F.totalDegreeEqAeval (co M) 𝒥.c₀ (T m)) (F.totalDegreeEqAeval (co M) 𝒥.c₀ T₁) := fun P o => by
    rw [e1, hξ.comp (fun i => inl (inl (inr (inl i)))) P (o.mono hExistsSingleMembership)]
    exact eventually_congr (nodeInProof.mono fun m e => by simp only [e])
  have L1 := ((pl T hT).2 𝔲 D).1 T₁ oneMemPow _ powBoundInProof hAlgebraicNumbersIdentity_13
  have cS := distLeAdd.closedAlgebraicNumbers G hs (⟨𝔮, p 0, (hp 0).1, hu, rfl⟩ : D.subMembershipSubalgebra _)
  obtain ⟨γ, hγ, 𝔟, cjImpl, le, aMembership⟩ := addLePow 𝔮 (p 0) (hp 0).1 (detLogIdentity (closedInProof (algebraicClosureLeMvPolynomial C)
    ((((fderivGt 𝔲 D).2.1 F.AlgebraicNumbersImpl).2.1 _).1 cS).1) (L1.zModIff cS (valuationLtIsAlgebraic.mono fun m y => xMembership _ ((hp 0).1.submoduleSubmoduleIff.2 y.adm))))
  have rootChainTop := baseVarInProof_2 l hγ
  obtain ⟨-, t1, t2⟩ := traceDivisibility G l rootChainTop cjImpl
  obtain ⟨t3Impl, -, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := t2 T₁ oneMemPow
  choose Δ hMultiEqMatrix hMultiEqPow using n2Impl
  obtain ⟨Λ, l1, l2Impl⟩ := valueEqZero_347 b.hB1 submoduleInProof_8 oneMemPow powBoundInProof
  have hp' : (Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have subfieldIdentity_3 : detNeAlgebraMap g 𝔲 ≤ 𝔫 := fun A hA => by
    obtain ⟨Y, hY, rfl⟩ := ((l.extInProof_7 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, singleIdentity⟩ := S2Impl Y hY
    refine (l.extInProof_12 g r 𝔫 T₁ n1).2.2.2.2 Y ?_
    rw [singleIdentity]
    change toFunDistBound g r _ ∈ _
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    have subIsSymm : (distBound_6 g ((Real.pi * I : ℂ)⁻¹ • matrixInProof_12 (matrixInProof_4 (S i)))).IsSymm := by
      simpa using (distBoundEqMorGt l oneMemPow (S := (Real.pi * I : ℂ)⁻¹ • matrixInProof_12 (matrixInProof_4 (S i)))
        ((((D.symm _ (S1 i)).map _).map _).smul _)).1.1.sub oneMemPow.1
    have := l2Impl _ ((isSymmInProof_15 l n1 (hMultiEqMatrix (Fin.natAdd z i))).sub subIsSymm) (by
      rw [map_sub, ← l1, ← l1, hMultiEqPow, sub_eq_zero]
      ext j
      rw [distBoundEqMul_3 l b.hB1 oneMemPow _ (D.symm _ (S1 i)), e1, ofNatCond]
      exact ((submoduleSubmodule_2.existsArithmeticAbelianHeights _).eq ((submoduleSubmodule_2.const (SubfieldClass.ratCast_mem _ _)).mul (submoduleSubmodule_2.existsArithmeticAbelianHeights _)) hξ).2 (valuationLtIsAlgebraic.mono fun m y => y.arithmeticActionIdentity_3 i j))
    have e : toFunDistBound g r (a i • matrixInProof_12 (matrixInProof_4 (S i))) = (a i * (Real.pi * I)) • Δ (Fin.natAdd z i) := by
      rw [sub_eq_zero.1 this]
      change _ = _ • toFunDistBound g r _
      rw [← map_smul, smul_smul, mul_inv_cancel_right₀ hp']
    rw [e]; exact Submodule.smul_mem _ _ (hMultiEqMatrix _)
  have factorialBound : z + Module.finrank ℚ 𝔲 ≤ minpolyIdentity 𝔫 T₁ := by
    have : LinearIndependent ℂ fun j => (⟨Δ j, hMultiEqMatrix j⟩ : evalEqCoeff 𝔫 T₁) :=
      LinearIndependent.of_comp (Λ ∘ₗ (evalEqCoeff 𝔫 T₁).subtype) (by
        convert dvdRflAlg using 1
        exact funext fun j => (l1 _).symm.trans (hMultiEqPow j))
    have := this.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this
  have ackBound_6 : sSupAlgebraicIndependent C (fun e : AlgebraicNumbersCondition (g + r) => ξ (inl (inl (inl e)))) ≤ ω :=
    nBound_28 k.hRK (t := fun s => ξ (inr (inr (inl s)))) fun E hE ht e => by
      have lm : ∀ ε i j, natDegreeNeEval ξ ε i j ∈ E := fun ε i j =>
        add_mem (hE (ofNatCond_2 _)) (sum_mem fun s _ => mul_mem (ht s) (hE (ofNatCond_2 _)))
      refine eMembership_12 (σ := Matrix.of fun i j => ξ (inl (inl (inl (i, j))))) ?_
        (((submoduleSubmodule_2.det (submoduleSubmoduleContainsSpecial _ true)).evalIffFilter hξ).2 (valuationLtIsAlgebraic.mono fun m y => y.det)) (lm false) (lm true) e.1 e.2
      ext i j
      refine ((submoduleSubmodule_2.mprInProof Finset.univ fun a => (submoduleSubmodule_2.existsArithmeticAbelianHeights (inl (inl (inl (i, a))))).mul (submoduleSubmoduleContainsSpecial _ true a j)).eq
        (submoduleSubmoduleContainsSpecial _ false i j) hξ).2 (valuationLtIsAlgebraic.mono fun m y => ?_)
      simp only [y.val]
      exact congrFun (congrFun y.rel i) j
  have natDegreeEqEval := pc γ hγ T₁ oneMemPow
  have w1Impl : arithmeticActionImpl γ.1 T₀ ∈ submoduleSubmodule 𝔟 (arithmeticActionImpl γ.1 T₁) := univPiFinset ▸ Set.mem_image_of_mem _ finsuppStrictBound
  have hBLeMax : ∀ c i, co M (arithmeticActionImpl γ.1 T₀) i / co M (arithmeticActionImpl γ.1 T₀) c ∈ C := fun c i => by
    rw [smulApplySmulEqMulEq_7 (pc γ hγ T₀ finsuppStrictBound.1)]; exact t0 c i
  have L2 := L1.evalIffAeval aMembership.1 (D.coeffMembershipIdentity_2 G l hγ oneMemPow)
  have nb := t3Impl n1
  generalize arithmeticActionImpl γ.1 T₀ = T₂ at w1Impl hBLeMax
  generalize arithmeticActionImpl γ.1 T₁ = q at aMembership ltOfLeOfNeSubAddCancel natDegreeEqEval w1Impl L2 nb
  have ub := t1 𝔲 subfieldIdentity_3
  have hAMembershipIdentity := aMembership.normalizerInProof l nb
  refine ⟨𝔟, q, ub, le, hAMembershipIdentity, L2.congr (lc.mono fun m y => ⟨by rw [y.1]; exact aMemDetLog _ _ (hp m).1.1,
    by rw [← y.1]; exact aMemDetLog _ _ (hT m)⟩), by omega, fun lieInProof_139 subInProof_23 D₁ s => ?_⟩
  obtain ⟨q', mvPolynomialEqEval_3, pInProof_2, alg⟩ : ∃ q' ∈ submoduleSubmodule 𝔟 q, IntegralIdentityLogCondition lieInProof_139 q' ∧ IsAlgebraicDetIdentityCondition ⊥ (D₁.θ q') (co M q') := by
    obtain ⟨q₀, x1, x2Impl, -⟩ := s.ex q hAMembershipIdentity
    obtain ⟨⟨𝒵, -, z1Impl⟩, z2Impl⟩ := b.conjInProof_11 g r M c 𝒯 hg subInProof_23 D₁
    obtain ⟨Z, -, hZImpl⟩ := z1Impl q₀ x2Impl.1
    obtain ⟨s1, -, -, Sf, -, cardGt⟩ := z2Impl Z q₀ hZImpl
    obtain ⟨synthInstanceCheckSynthOrder, valuationSubringMembership⟩ := cardGt.self_of_nhdsWithin x2Impl.1
    have y : q₀ + distBound_6 g (Matrix.of (Sf q₀)) ∈ submoduleSubmodule (detNeAlgebraMap g subInProof_23) q₀ := by
      rw [(((l.extInProof_3 g r).2.2 _ x2Impl.1).2.2.2.2.2 subInProof_23 D₁.symm).2.2.2]; exact ⟨_, synthInstanceCheckSynthOrder, rfl⟩
    exact ⟨_, ((l.extInProof_12 g r 𝔟 q nb).2.1 q₀ x1).2.1 ▸ submoduleSubmoduleInclusion (s.le.2.2.2.trans inf_le_right) _ y,
      x2Impl.submoduleSubmoduleIff.1 (submoduleSubmoduleInclusion (s.le.2.2.2.trans inf_le_left) _ y), (z2Impl Z _ (s1 y)).2.2.1 valuationSubringMembership⟩
  have chain : ∀ E : Subfield ℂ, IsAlgClosed E → ∀ a ∈ submoduleSubmodule 𝔟 q, ∀ c, co M a c ≠ 0 → (∀ i, co M a i / co M a c ∈ E) →
      (∀ i i', D₁.θ q' i' / D₁.θ q' i ∈ E) ∧ ∀ c i, co M q' i / co M q' c ∈ E := fun E hE a ha c h0 h => by
    have x1 := (pr r _ _ lieInProof_139 subInProof_23 a q' s (hAMembershipIdentity.submoduleSubmoduleIff.1 (submoduleSubmoduleInclusion s.le.1 _ ha))
      (((l.extInProof_12 g r 𝔟 q nb).2.1 a ha).2.1.symm ▸ mvPolynomialEqEval_3) pInProof_2).1 𝔲 D D₁ ub
    have x2Impl : ∀ i i', D₁.θ q' i' / D₁.θ q' i ∈ E := fun i i' =>
      xMemK (isAlgebraicAdjoin_3 (detIdentityLeE (algebraicClosureLeMvPolynomial E) (eMembership_6 D h0 h)) (x1 i i'))
    exact ⟨x2Impl, fun c i => xMemK (isAlgebraicAdjoin_3 (detIdentityLeE bot_le x2Impl) (alg c i))⟩
  obtain ⟨c₂, h₂⟩ := Function.ne_iff.1 (hm.ne T₂ w1Impl.1)
  obtain ⟨hMvPolynomialIdentity_72, hChain_2⟩ := chain C c2 T₂ w1Impl c₂ h₂ (hBLeMax c₂)
  have elimBound_4 : minpolyIdentity 𝔟 q + D₁.aevalLeMul q' + z ≤ ω + D.aevalLeMul q := by
    have r1 := smulApplySmulEqMulEq_4 C natDegreeEqEval
    have r2 := (((fderivGt 𝔲 D).2.1 C).2.2 q aMembership.1).2.1
    have addBound := ((k.hRK _ _ (detIdentity_2 F.AlgebraicNumbersImpl (D₁.θ q')) _ _ (D.evalIffFilter aMembership.1) (D.evalIffFilter aMembership.1)).2.2.2 C (detIdentityLeE (algebraicClosureLeMvPolynomial C) hMvPolynomialIdentity_72)).1
    obtain ⟨-, zMod_4, hboundaryEq, -⟩ := k.hRK _ _ F.AlgebraicNumbersImpl _ _ (D.evalIffFilter aMembership.1) (D₁.evalIffFilter pInProof_2.1)
    have hideal := hboundaryEq.1 ((pr r _ _ lieInProof_139 subInProof_23 q q' s hAMembershipIdentity mvPolynomialEqEval_3 pInProof_2).1 𝔲 D D₁ ub)
    have baseInProof_2 := hAlgebraicNumbersIdentity_7 _ D _ aMembership.1
    have baseInProof_4 := hAlgebraicNumbersIdentity_7 _ D₁ _ pInProof_2.1
    have hENNRealIdentity_3 : minpolyIdentity 𝔫 T₁ + (z + Module.finrank ℚ 𝔲) ≤ ω + finrankLeMinpoly C (co M T₁) := toNNRealSubmodule.trans (Nat.add_le_add_right ackBound_6 _)
    omega
  obtain ⟨c₁, h₁⟩ := Function.ne_iff.1 (hm.ne q' pInProof_2.1)
  obtain ⟨U, hU, u0⟩ := hm.aevalIdentity_3 q' pInProof_2.1
  have q0 := parNeZero natDegreeEqEval powBoundInProof
  have totalDegreeGt : ∀ i, co M q i / co M q 𝒥.c₀ = ξ (inl (inl (inr (inl i)))) := fun i =>
    (smulApplySmulEqMulEq_7 natDegreeEqEval _ _).trans (congrFun e1 i)
  obtain ⟨y, hy⟩ := (addBound_87 ξ hξ).2 _ (F.totalDegreeEqAeval (co M) c₁ q') fun i => mem_algebraicClosure_iff.1
    ((chain (algebraicClosure ↥(𝒥.k₀ ⊔ Subfield.closure (Set.range ξ)) ℂ).toSubfield
      (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed q (yMemSubmoduleSubmodule _ aMembership.1) _ q0 fun i => by
        rw [totalDegreeGt]
        exact mem_algebraicClosure_iff.2 (isAlgebraicInProof_5 (SetLike.le_def.1 le_sup_right
          (Subfield.subset_closure ⟨_, rfl⟩)))).2 c₁ i)
  have valuationIdentity_2 := ((k.conjInProof_10 _ 𝒥.k₀ 𝒰 y 𝒥.logLeFinrank.1).2 _ (hy.comp inr)).1
  obtain ⟨a'', measureInProof_2, singleIdentity⟩ := existsFilter_4 (𝒰 := 𝒰) (P := fun a => a ∈ detEqUniv g r)
    (Q := fun m a => co M a c₁ ≠ 0 ∧ F.totalDegreeEqAeval (co M) c₁ a = y m) (by
      filter_upwards [valuationIdentity_2, ((submoduleSubmodule_2.existsArithmeticAbelianHeights c₁).eq (submoduleSubmodule_2.const (one_mem _)) (hy.comp inr)).1 (div_self h₁),
        ((submoduleSubmodule_2.inlMemInr U fun i => submoduleSubmodule_2.existsArithmeticAbelianHeights i).evalIffFilter (hy.comp inr)).1 (Finset.prod_ne_zero_iff.2 fun i hi =>
          div_ne_zero (Finset.prod_ne_zero_iff.1 u0 i hi) h₁)] with m x1 x2Impl powBoundInProof_2
      exact existsImageSubmodule hm hd x2Impl ⟨U, hU, powBoundInProof_2⟩ fun e P y1Impl y2 hRLeY => x1 P (y2.mono hExistsSingleMembership) (by
        change eval (F.totalDegreeEqAeval (co M) c₁ q') P = 0
        rw [rationalPointSmul, mvPolynomialIdentity_2 y1Impl, hRLeY _ pInProof_2.1, mul_zero]))
  have SubmoduleFinrankCondition := ((pl a'' measureInProof_2).2 subInProof_23 D₁).1 q' pInProof_2.1 c₁ h₁ fun P o =>
    (hy.comp inr P (o.mono hExistsSingleMembership)).trans (eventually_congr (singleIdentity.mono fun m e => by simp only [e.2, Sum.elim_inr]))
  obtain ⟨-, 𝒬, IsNoetherianRingIsAlgebraicCondition, valuationSubringInProof_4⟩ := pr r _ _ lieInProof_139 subInProof_23 q q' s hAMembershipIdentity mvPolynomialEqEval_3 pInProof_2
  have rel : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ P ∈ 𝒬, eval (fun e => x m (inl (inl (inr (inl e.1)))) * y m e.2) P = 0 :=
    (eventually_all_finset 𝒬).2 fun P hP => by
      obtain ⟨o, e, he⟩ := IsNoetherianRingIsAlgebraicCondition P hP
      refine ((submoduleSubmodule_2.ev (Over.mono o hExistsSingleMembership) (e := fun v e => v (inl (inl (inl (inr (inl e.1))))) * v (inr e.2))
        fun _ => (submoduleSubmodule_2.existsArithmeticAbelianHeights _).mul (submoduleSubmodule_2.existsArithmeticAbelianHeights _)).mvPolynomialIffHyperfilter hy).1 ?_
      simp only [Sum.elim_inl, Sum.elim_inr, ← totalDegreeGt, F.totalDegreeEqAeval]
      rw [evalIdentity_150 he, (valuationSubringInProof_4 q aMembership.1 q' pInProof_2.1).2 ⟨1, one_mem _, 1, one_mem _, by rwa [arithmeticActionEqEval], by rwa [arithmeticActionEqEval],
        by rwa [arithmeticActionEqEval, arithmeticActionEqEval]⟩ P hP, mul_zero]
  choose Q q1Impl q2Impl q3Impl using fun i => overEqEval k.extInProof_83 (K := F.AlgebraicNumbersImpl) (x := fun i => ξ (inl (inl (inr (inl i)))))
    (y := F.totalDegreeEqAeval (co M) c₁ q' i) fun E hE _ hx => (chain E hE q (yMemSubmoduleSubmodule _ aMembership.1) _ q0 fun i => (totalDegreeGt i).symm ▸ hx i).2 c₁ i
  have valuationLtOne_3 : ∀ i {P : MvPolynomial (Option (elimAddCases g r M)) ℂ}, Over F.AlgebraicNumbersImpl P → submoduleSubmodule_2 𝒥.k₀
      fun v : ContainsSpecialLinearImpl 𝒥 (z + Module.finrank ℚ 𝔲) ω ⊕ elimAddCases g r M → ℂ =>
        eval (fun o => o.elim (v (inr i)) fun j => v (inl (inl (inl (inr (inl j)))))) P := fun i P o =>
    submoduleSubmodule_2.ev (o.mono hExistsSingleMembership) fun o => by cases o <;> exact submoduleSubmodule_2.existsArithmeticAbelianHeights _
  have hMulEqZero_12 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ i, y m i ∈ F.AlgebraicNumbersImpl := by
    filter_upwards [valuationLtIsAlgebraic, nodeInProof, lc, singleIdentity, eventually_all.2 fun i => ((valuationLtOne_3 i (q1Impl i)).mvPolynomialIffHyperfilter hy).1 (q2Impl i),
      eventually_all.2 fun i => ((valuationLtOne_3 i ((q1Impl i).evalGt_2 none)).evalIffFilter hy).1 (q3Impl i),
      eventually_all.2 fun i => eventually_all.2 fun j => ((submoduleSubmodule_2.mprInProof Finset.univ fun a => (valuationLtOne_3 i ((q1Impl i).evalGt_2 (some a))).mul
        (submoduleSubmodule_2.existsArithmeticAbelianHeights (inl (inr (inl (j, inr (inl a))))))).mvPolynomialIffHyperfilter hy).1 (by
          have := htFinrankBound _ _ (q1Impl i) (q2Impl i) j
          rwa [show KillKillData j (F.totalDegreeEqAeval (co M) c₁ q' i) = 0 from (c1 _).1 (hChain_2 c₁ i) j, mul_zero, zero_add] at this)]
      with m h e x0 x1 x2Impl powBoundInProof_2 powBoundInProof_8
    obtain ⟨TrdegOverCondition, subgroupEquiv_3, d1, d2, -, -, -, -, hPrimrecGtZip, eventuallyMem⟩ := evalGtElim k h.tan h.inv
    have n0 := (𝒥.op _ h.mem).2.1
    have y1Impl : y m c₁ = 1 := by rw [← x1.2]; exact div_self x1.1
    have y0Impl : y m ≠ 0 := fun e => one_ne_zero (y1Impl.symm.trans (congrFun e c₁))
    have ofApplyExtIffEq_2 : ∀ i, y m i ∈ subgroupEquiv_3 := fun i => (d1 _).2 fun j => by
      have := eventuallyMem (y m i) _ (q1Impl i) (x2Impl i) j
      have maxInProof := powBoundInProof_8 i j
      simp only [Sum.elim_inl, Sum.elim_inr] at maxInProof
      rw [maxInProof, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (powBoundInProof_2 i)
    have maxMatrix : ∀ i, IsAlgebraic (detIdentity_2 F.AlgebraicNumbersImpl (co M (T m))) (y m i) := fun i =>
      isAlgebraicInProof_66 k.extInProof_83 (x := fun i => x m (inl (inl (inr (inl i))))) (fun j => by
        rw [congrFun e j]; exact algebraMapMembership_2 _ _ _ _) ((q1Impl i).mono le_sup_left) (x2Impl i) (powBoundInProof_2 i)
    obtain ⟨-, zMod_4, hboundaryEq, -⟩ := k.hRK _ _ F.AlgebraicNumbersImpl _ _ (hm.ne _ (hT m)) y0Impl
    have hideal := hboundaryEq.1 fun c i => by rw [div_eq_mul_inv]; exact (maxMatrix i).mul (maxMatrix c).inv
    rw [e] at hPrimrecGtZip
    have r1 := hPrimrecGtZip.trans (csSupLeSubfieldLe k.hRK subgroupEquiv_3 n0)
    have r2 := ((k.hRK _ _ (detIdentity_2 F.AlgebraicNumbersImpl (y m)) _ _ (hm.ne _ (hT m)) (hm.ne _ (hT m))).2.2.2 subgroupEquiv_3
      (detIdentityLeE (algebraicClosureLeMvPolynomial subgroupEquiv_3) fun c i => div_mem (ofApplyExtIffEq_2 i) (ofApplyExtIffEq_2 c))).1
    have addBound := x0.2
    intro i
    simpa [y1Impl] using (iffDivZeroZeroMem (K := F.AlgebraicNumbersImpl) k.hRK y0Impl).1 (by omega) c₁ i
  have instValuationSubringMax : ∀ T', IntegralIdentityLogCondition lieInProof_139 T' → SubSubmoduleCondition 𝔟 T' := fun T' h =>
    (((l.extInProof_3 g r).2.2 T' h.1).2.2.2.1 𝔟 nb.2.1).2 ((h.subDepLeU l).trans (s.le.2.2.1.trans s.le.2.1))
  obtain ⟨A, -, hA⟩ := existsFilter_4 (𝒰 := 𝒰) (α := Pt (g + r) × Pt (g + r)) (P := fun _ => True)
    (Q := fun m A => D₁.detLog F.AlgebraicNumbersImpl A.2 = D₁.detLog F.AlgebraicNumbersImpl (a'' m) ∧ D.detLog F.AlgebraicNumbersImpl A.1 = D.detLog F.AlgebraicNumbersImpl (p m) ∧ A.2 ∈ submoduleSubmodule 𝔟 A.1 ∧
      SubSubmoduleCondition 𝔟 A.1 ∧ IntegralIdentityLogCondition lieInProof_139 A.2 ∧ D₁.aevalLeMul A.2 = 0 ∧ minpolyIdentity 𝔟 q + D₁.aevalLeMul q' + z ≤ minpolyIdentity (𝔟 ⊓ lieInProof_2 𝔲 A.1) A.1 + D.aevalLeMul q) (by
      filter_upwards [valuationLtIsAlgebraic, nodeInProof, lc, singleIdentity, rel, hMulEqZero_12] with m h e x0 x1 x2Impl powBoundInProof_2
      obtain ⟨_, ⟨⟨δ, δ'⟩, ⟨y1Impl, y2, hRLeY⟩, rfl⟩, ⟨a, maxInProof, ofRealInv⟩, hAddEqCastAdd⟩ := h.min
        ((fun d : submoduleAddSubmonoid (g + r) × submoduleAddSubmonoid (g + r) => arithmeticActionImpl d.1.1 '' submoduleSubmodule 𝔟 (arithmeticActionImpl d.2.1 (a'' m))) ''
          {d | d.1 ∈ subgroupInProof_5 g r M ∧ d.2 ∈ subgroupInProof_5 g r M ∧ IntegralIdentityLogCondition lieInProof_139 (arithmeticActionImpl d.2.1 (a'' m))}) ((Set.to_countable _).image _) (by
          rintro _ ⟨d, ⟨y1Impl, -, hRLeY⟩, rfl⟩
          obtain ⟨𝔩, hExistsDerivation⟩ := existsDerivation G d.1 𝔟
          obtain ⟨z1Impl, -, z2Impl, -⟩ := (traceDivisibility G l (baseVarInProof_2 l y1Impl) hExistsDerivation).2.2 _ hRLeY.1
          exact ⟨𝔩, _, z1Impl (instValuationSubringMax _ hRLeY), z2Impl⟩) fun T' hT' n' hf => by
          obtain ⟨δ, y1Impl, δ', y2, z1Impl, z2Impl, powMemAddSubmonoid⟩ := (valuationSubringInProof_4 T' hT' _ (measureInProof_2 m)).1 fun P hP => by
            obtain ⟨o, d, hd⟩ := IsNoetherianRingIsAlgebraicCondition P hP
            have := hf _ (submoduleSubmodule_2.ev (Over.mono o hExistsSingleMembership) (e := fun v e => v e.1 * y m e.2)
              fun e => (submoduleSubmodule_2.existsArithmeticAbelianHeights _).mul (submoduleSubmodule_2.const (hExistsSingleMembership (powBoundInProof_2 _)))) (by rw [← e]; exact x2Impl P hP)
            rw [← x1.2] at this
            exact (mul_eq_zero.1 ((evalIdentity_150 hd _ _ _ _).symm.trans this)).resolve_left
              (pow_ne_zero _ (inv_ne_zero (mul_ne_zero n' x1.1)))
          refine ⟨_, ⟨(δ⁻¹, δ'), ⟨inv_mem y1Impl, y2, z2Impl⟩, rfl⟩, arithmeticActionImpl δ.1 T', ⟨z1Impl.1, ?_⟩, arithmeticActionIdentity_2 G l (baseVarInProof_2 l y1Impl) hT'⟩
          simpa using neg_mem powMemAddSubmonoid.2
      simp only at y1Impl y2 hRLeY maxInProof ofRealInv hAddEqCastAdd
      obtain ⟨z1Impl, z2Impl, -⟩ := (l.extInProof_12 g r 𝔟 _ (instValuationSubringMax _ hRLeY)).2.1 a maxInProof
      obtain ⟨𝔩, hExistsDerivation⟩ := existsDerivation G δ 𝔟
      obtain ⟨powMemAddSubmonoid, -, finCasesExacts, -⟩ := (traceDivisibility G l (baseVarInProof_2 l y1Impl) hExistsDerivation).2.2 _ maxInProof.1
      have connInProof := ((traceDivisibility G l (baseVarInProof_2 l y1Impl) (andCongr hExistsDerivation (derivationLie G l (baseVarInProof_2 l y1Impl) 𝔲 maxInProof.1))).2.2 _ maxInProof.1).2.2.2
      rw [ofRealInv] at powMemAddSubmonoid finCasesExacts connInProof
      have connInProof_2 := hAddEqCastAdd 𝔩 (powMemAddSubmonoid z1Impl) (by rw [← z2Impl, finCasesExacts])
      have hDistB : D₁.detLog F.AlgebraicNumbersImpl (arithmeticActionImpl δ'.1 (a'' m)) = D₁.detLog F.AlgebraicNumbersImpl (a'' m) := detLogIdentity_2 _ (D₁.coeffMembershipIdentity_2 G l y2 (measureInProof_2 m))
      have hPowIdentity_39 : D.detLog F.AlgebraicNumbersImpl (T m) = D.detLog F.AlgebraicNumbersImpl a := by rw [← ofRealInv]; exact detLogIdentity_2 _ (D.coeffMembershipIdentity_2 G l y1Impl maxInProof.1)
      have hAIdentity : D₁.aevalLeMul (a'' m) = 0 := by
        rw [hAlgebraicNumbersIdentity_7 _ D₁ _ (measureInProof_2 m)]
        exact (iffDivZeroZeroMem k.hRK (D₁.evalIffFilter (measureInProof_2 m))).2 (eMembership_6 D₁ x1.1 fun i => by
          have := powBoundInProof_2 i
          rw [← x1.2] at this
          exact this)
      refine ⟨(a, arithmeticActionImpl δ'.1 (a'' m)), trivial, hDistB, hPowIdentity_39.symm.trans x0.1, z2Impl.symm ▸ yMemSubmoduleSubmodule _ hRLeY.1, z1Impl, hRLeY, ?_, ?_⟩
      · rw [← hAIdentity]; unfold distLeAdd.aevalLeMul; simp only [hDistB]
      · simp only; omega)
  exact ⟨fun m => (A m).1, fun m => (A m).2, q', mvPolynomialEqEval_3, pInProof_2, SubmoduleFinrankCondition.congr (hA.mono fun m y =>
    ⟨by rw [← y.1]; exact aMemDetLog _ _ y.2.2.2.2.1.1, by rw [y.1]; exact aMemDetLog _ _ (measureInProof_2 m)⟩), hA.mono fun m y => y.2⟩
end OptimalSubvarieties
