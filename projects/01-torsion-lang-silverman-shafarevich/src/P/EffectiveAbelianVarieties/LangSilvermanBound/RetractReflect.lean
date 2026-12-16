import P.EffectiveAbelianVarieties.LangSilvermanBound.AvoidsCenters
import P.EffectiveAbelianVarieties.ThetaValueHeights.RetractSumIdentity

namespace ExplicitAbelianVarieties.RelativeFormImpl

open ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix ThetaConstants ThetaConstants.repEqZero SubgroupRingAutMatrixActionData ThetaHeights ThetaHeights.RealCondition_5

namespace MkZsmulMkSumTheory

section
open AlgebraicNumberSetting AllData ComplexTori.T Module
variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem submoduleIdentity_274 {L : AddSubgroup (ZmultiplesCarrier n)} (h : L ≤ ChartsAndUniformization.submoduleInProof_19 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 n, m • a ∈ L) : ∃ T l, AevalMatrixCondition L T l ∧
      (∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 _, ∑ j, c j • continuousLinearMapProj j (T a) ∈ L) ∧
      ∀ (j : Fin 8) (x : ZmultiplesCarrier n), T.symm (inj (m := fun _ : Fin 8 => n) j x) ∈ ChartsAndUniformization.submoduleInProof_19 _ → x ∈ L := by
  classical
  obtain ⟨A, s, a₁, a₂, e⟩ := mulEqAdd_17 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : ZmultiplesCarrier (subringAlgebraicNumbers n) →ₗ[ℚ] Fin 4 → ZmultiplesCarrier n := LinearMap.pi fun i => continuousLinearMapProj (σ (.inl i))
  let q : ZmultiplesCarrier (subringAlgebraicNumbers n) →ₗ[ℚ] Fin 4 → ZmultiplesCarrier n := LinearMap.pi fun i => continuousLinearMapProj (σ (.inr i))
  have all : ∀ {P : ZmultiplesCarrier n → Prop} {a : ZmultiplesCarrier (subringAlgebraicNumbers n)}, (∀ i, P (p a i)) → (∀ i, P (q a i)) →
      ∀ i, P (continuousLinearMapProj i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have injectiveIdentity : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨linearIndependentIdentity fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, subIsSymm a b = complLinearMap (p a) (p b) + complLinearMap (q a) (q b) := fun a b => by
    rw [sumIdentity_40, ← σ.sum_comp, Fintype.sum_sum_type, linearMapIdentity_5, linearMapIdentity_5]
    rfl
  let r := q - linearMapProj_2 A ∘ₗ p
  let L' : AddSubgroup (ZmultiplesCarrier (subringAlgebraicNumbers n)) :=
    { carrier := {a | (∀ i, p a i ∈ addSubgroupInProof_26 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ addSubgroupInProof_26 L := fun a p b q => zIdentity_12 (h p) (h q)
  have low : ∀ a, (∀ i, continuousLinearMapProj i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (gMembership_8 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • continuousLinearMapProj i a ∈ ChartsAndUniformization.submoduleInProof_19 n := fun a x =>
    all (P := fun y => m • y ∈ ChartsAndUniformization.submoduleInProof_19 n) (fun i => submoduleMembership_35 k (x.1 i)) fun i => submoduleMembership_35 k (by
      have := add_mem (le (x.2 i)) (gMembership_8 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : AddMonoidEndSubmoduleData (M := ⊥) 1 m L' := ⟨m0, fun a => (addMemAddSubgroup h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := injectiveIdentity u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => submoduleIff_18.2 fun i => map_nsmul (continuousLinearMapProj i) m a ▸ up a x i, fun g a a' x y => by
      have := submoduleIff_18.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i => map_nsmul (continuousLinearMapProj i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : snocLast) :=
    { to_finiteDimensional := (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ AlgebraicNumbers)) }
  obtain ⟨T, t₁, t₂⟩ := st.valuationEqOne_4
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (continuousLinearMapProj i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    ⟨σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by simp, fun a x => ?_⟩,
    fun j x hx => ?_⟩
  rotate_left
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - linearMapProj_2 A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, sumIdentity_108]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  · have hL' : inj (m := fun _ : Fin 8 => n) j x ∈ L' := by
      simpa only [T.apply_symm_apply] using (t₂ _).2 hx
    obtain ⟨i | i, rfl⟩ := σ.surjective j
    · have hp : p (inj (m := fun _ : Fin 8 => n) (σ (.inl i)) x) = Pi.single i x := by
        funext i'
        simp [p, injEqSingle, Pi.single_apply]
      have hq : q (inj (m := fun _ : Fin 8 => n) (σ (.inl i)) x) = 0 := by
        funext i'
        simp [q, injEqSingle]
      have hx : x ∈ addSubgroupInProof_26 L := by simpa [hp] using hL'.1 i
      have hA (i') : A i' i • x ∈ L := by
        have := hL'.2 i'
        simp only [r, LinearMap.sub_apply, LinearMap.comp_apply, hp, hq] at this
        rw [Pi.sub_apply, sumIdentity_108] at this
        simpa [Pi.single_apply, -zsmul_eq_mul] using this
      have hs : s • x ∈ L := by
        have hs : s = ∑ i', A i' i * A i' i := by
          simpa [Matrix.mul_apply] using (congrFun (congrFun a₂ i) i).symm
        rw [hs, Finset.sum_smul]
        exact sum_mem fun i' _ => by rw [mul_smul]; exact zsmul_mem (hA i') _
      have hm : (m * m) • x ∈ L := by
        rw [mul_smul]
        exact k _ (submoduleMembership_35 k hx)
      have one : ((m * m : ℕ) : ℤ) - s = 1 := by push_cast; linarith
      have hm' : ((m * m : ℕ) : ℤ) • x ∈ L := by rw [natCast_zsmul]; exact hm
      have := sub_mem hm' hs
      rwa [← sub_smul, one, one_smul] at this
    · have hp : p (inj (m := fun _ : Fin 8 => n) (σ (.inr i)) x) = 0 := by
        funext i'
        simp [p, injEqSingle]
      have hq : q (inj (m := fun _ : Fin 8 => n) (σ (.inr i)) x) = Pi.single i x := by
        funext i'
        simp [q, injEqSingle, Pi.single_apply]
      have := hL'.2 i
      simpa [r, hp, hq] using this
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - linearMapProj_2 A _ i = y (_ - linearMapProj_2 A _ i)
  rw [map_sub, sumIdentity_108, sumIdentity_108, map_sum]
  simp only [map_zsmul]
  rfl

end

end MkZsmulMkSumTheory

open MkZsmulMkSumTheory in
theorem retractReflect : BoxConditionCondition := by
  intro g k Γ X
  obtain ⟨T, l, z, ⟨i₀, d, d₁, retract⟩, reflect⟩ := submoduleIdentity_274 X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ subringAlgebraicNumbers (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := blockDiagonalInProof fun _ : Fin 8 => X.pNeEval
  obtain ⟨W, w, lin⟩ : ∃ W, subringMvPolynomial W ∧ MatrixCondition_7 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := symIdentity_14 z.sp
    obtain ⟨-, s, w₂⟩ := matrixDistinct_2 block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (existsEncArr a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ := And.intro (existsSymDistinctInjective w) (existsSymDistinctInjective block)
  have back : MatrixCondition_7 _ W T.symm.toLinearMap := (s'.natDegreeNeEval s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.natDegreeNeEval s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (continuousLinearMapProj i ∘ₗ T.toLinearMap) ∘ₗ aevalIff_2 q.symm
  let ψ (i : Fin 8) := aevalIff_2 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (aevalIff_2 q (T.symm a)) = continuousLinearMapProj i a :=
    congrArg (continuousLinearMapProj i) ((congrArg T (aevalIffEqA q.symm _)).trans (T.apply_symm_apply a))
  have evalEqUniv (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ submoduleInProof_19 _ := by
    simpa only [aevalIffEqA] using aevalIffMembership q (z.low (aevalIff_2 q.symm a) o)
  have isometry (a b) : ∑ i, subIsSymm (φ i a) (φ i b) = subIsSymm a b :=
    ((sumIdentity_40 _ _).symm.trans (z.sp _ _)).trans (aevalIffIdentity_5 q.symm a b)
  have reindex : MatrixCondition_7 (W.submatrix q q) W (aevalIff_2 q.symm) := by simpa using submatrixAevalIff q.symm (W.submatrix q q)
  have down (i) : MatrixCondition_7 _ _ (φ i) := linearMapCompApply reindex (linearMapCompApply lin (blockDiagonalInProof_2 i))
  have up (i) : MatrixCondition_7 _ _ (ψ i) := linearMapCompApply (linearMapCompApply (blockDiagonalInj (W := fun _ : Fin 8 => X.Ω) i) back) (submatrixAevalIff q W)
  have sum (a) : ∑ i, ψ i (φ i a) = a := by
    have glue : ∑ i, inj (m := fun _ : Fin 8 => Fin g) i (continuousLinearMapProj i (T (aevalIff_2 q.symm a))) = T (aevalIff_2 q.symm a) := by
      refine Prod.ext (funext fun ⟨j, x⟩ => ?_) (funext fun ⟨j, x⟩ => ?_) <;>
        simp [inj, linearIndependentIdentity, continuousLinearMapProj, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, apply_ite, ite_apply,
          LinearMap.funLeft_apply]
    change ∑ i, aevalIff_2 q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i (continuousLinearMapProj i (T (aevalIff_2 q.symm a))))) = a
    rw [← map_sum, ← map_sum, glue, T.symm_apply_apply, aevalIffEqA]
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a : ZmultiplesCarrier (Fin g) ⧸ X.lattice) = (φ i a' : ZmultiplesCarrier (Fin g) ⧸ X.lattice) := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact ⟨_, fun i => (hx i).symm.trans (congrArg _ (pi i (linearIndependentIdentity x)).symm)⟩
  obtain ⟨Φ, hΦ⟩ := existsAddMonoidEnd X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) (submoduleInProof_19 _)
    (fun a o => low a fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => by
      obtain ⟨a', m, h⟩ := actionEqLattice X z σ (aevalIffMembership q.symm o)
      refine ⟨aevalIff_2 q a', aevalIffMembership q m, fun i => (h i).trans ?_⟩
      change _ = ((continuousLinearMapProj i (T (aevalIff_2 q.symm (aevalIff_2 q a'))) : ZmultiplesCarrier (Fin g)) : ZmultiplesCarrier (Fin g) ⧸ X.lattice)
      rw [show aevalIff_2 q.symm (aevalIff_2 q a') = a' from aevalIffEqA q.symm a']
  have finiteIndexInProof_33 (σ) (a a' : ZmultiplesCarrier (Fin (8 * g))) (e : Φ σ a = a') (i : Fin 8) :
      X.action σ (l • φ i a : ZmultiplesCarrier (Fin g)) = (l • φ i a' : ZmultiplesCarrier (Fin g)) := by
    obtain ⟨c, hc⟩ := move σ a
    rw [QuotientAddGroup.mk_nsmul, map_nsmul, hc, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem,
      ← smul_sub, ← map_sub]
    exact z.up _ (aevalIffMembership q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e))) i
  have law (σ) := X.preimageImpl (submatrixInProof_2 q w) down isometry z.ne (fun a o i => z.up _ (aevalIffMembership q.symm o) i) σ
    (u := Φ σ) (finiteIndexInProof_33 σ)
  let Y : SubgroupRingAutMatrixActionData (8 * g) 1 Γ := ⟨W.submatrix q q, submoduleInProof_19 _, Φ, submatrixInProof_2 q w, one_ne_zero, le_rfl,
    fun l o => by rwa [one_smul], fun σ => (law σ).1, fun σ => (law σ).2⟩
  choose N lamIdentityMatrix hN using fun i : Fin 8 => matrixConditionEqSum X.pNeEval (submatrixInProof_2 q w) up (Pi.single i 1)
  choose P _ hP using fun i : Fin 8 => matrixConditionEqSum (submatrixInProof_2 q w) X.pNeEval down (Pi.single i 1)
  obtain ⟨Q, powIdentity_18, hQ⟩ := matrixConditionEqSum (submatrixInProof_2 q w) X.pNeEval down d
  have hN' (i a) : N i (existsEncArr a) = existsEncArr (ψ i a) := by
    rw [hN]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hP' (i a) : P i (existsEncArr a) = existsEncArr (φ i a) := by
    rw [hP]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hQ' (a) : Q (existsEncArr a) = existsEncArr ((∑ i, d i • φ i) a) := by
    rw [hQ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  let ψ' (i : Fin 8) : Hom X Y := ⟨ψ i, (N i).toLinearMap, hN' i, (lamIdentityMatrix i).1, fun a o => low _ fun j => by
    rw [evalEqUniv]
    split_ifs
    exacts [o, zero_mem _], fun σ a a' e => hΦ σ _ _ fun j => by
      change X.action σ (φ j (ψ i a) : ZmultiplesCarrier (Fin g) ⧸ X.lattice) = (φ j (ψ i a') : ZmultiplesCarrier (Fin g) ⧸ X.lattice)
      rw [evalEqUniv, evalEqUniv]
      split_ifs
      · exact e
      · rw [QuotientAddGroup.mk_zero, map_zero]⟩
  let χ : Hom Y X := ⟨∑ i, d i • φ i, Q.toLinearMap, hQ', powIdentity_18.1, fun a o => by
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    exact retract _ (aevalIffMembership q.symm o), fun σ a a' e => by
      obtain ⟨c, hc⟩ := move σ a
      have m := retract _ (aevalIffMembership q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)))
      change _ = ((∑ i, d i • φ i (a' : ZmultiplesCarrier (Fin (8 * g))) : ZmultiplesCarrier (Fin g)) : ZmultiplesCarrier (Fin g) ⧸ X.lattice)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul,
        map_sum, map_zsmul, hc]
      have : ((∑ i, d i • φ i c : ZmultiplesCarrier (Fin g)) : ZmultiplesCarrier (Fin g) ⧸ X.lattice) = ((∑ i, d i • φ i a' : ZmultiplesCarrier (Fin g)) :) := by
        rw [QuotientAddGroup.eq_iff_sub_mem, ← Finset.sum_sub_distrib]
        simp only [← smul_sub, ← map_sub]
        exact m
      simpa only [QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul] using this⟩
  refine ⟨Y, ψ', χ, i₀, fun i => ⟨fun x y => ?_, fun a o => ?_⟩, ⟨d, d₁, fun i x => ?_⟩, fun b => ?_, fun b => ?_⟩
  · refine denseRangeInProof_3.induction_on₂ (p := fun x y => sym (N i x) (N i y) = sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y
    rw [hN', hN', symIdentity_11, symIdentity_11, ← isometry]
    simp [evalEqUniv, apply_ite, ite_apply, linearMapIdentity]
  · have m := aevalIffMembership q.symm o
    change aevalIff_2 q.symm (aevalIff_2 q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i a))) ∈ _ at m
    exact reflect i a (by rwa [show aevalIff_2 q.symm (aevalIff_2 q _) = _ from aevalIffEqA q.symm _] at m)
  · refine denseRangeInProof_3.induction_on (p := fun x => Q (N i x) = d i • x) x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
    rw [hN', hQ']
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, evalEqUniv, smul_ite, smul_zero]
    ext <;> simp [existsEncArr]
  · exact ⟨fun i => φ i b, (sum b).symm⟩
  · refine ⟨fun i => P i b, denseRangeInProof_3.induction_on (p := fun x => x = ∑ i, N i (P i x)) b
      (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_⟩
    simp only [hP', hN']
    conv_lhs => rw [← sum a]
    ext <;> simp [existsEncArr, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]

end ExplicitAbelianVarieties.RelativeFormImpl
