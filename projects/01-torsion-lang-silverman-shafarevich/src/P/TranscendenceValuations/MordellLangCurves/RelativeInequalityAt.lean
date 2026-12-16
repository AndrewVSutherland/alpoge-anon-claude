import P.TranscendenceValuations.MordellLangCurves.FiniteDimensionalNeIsIntegral
import P.TranscendenceValuations.MordellLangCurves.Cone
import P.TranscendenceValuations.MordellLangCurves.MvPolynomial2
import P.TranscendenceValuations.MordellLangCurves.Aeval
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights ENNReal
noncomputable section

abbrev ArithmeticUnivCondition : Prop := Arithmetic.V.PairNumberFieldCondition_2 Set.univ fun C L => C * (1 + L)

section
variable {Ω B : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [Fintype B] {n t : ℕ}
def elimAlg (y : Fin n → Ω) (u : B → Fin n → Ω) : Option (Fin n ⊕ B × Fin n) → Ω :=
  fun o => o.elim 1 (Sum.elim y fun p => u p.1 p.2)
omit [Fintype B] in
theorem isAlgebraicInProof_54 (L : Type) [Field L] [Algebra L Ω] (y : Fin n → Ω) (u : B → Fin n → Ω)
    (alg : ∀ β i, IsAlgebraic (adjoin AlgebraicClosureCarrier (Set.range y)) (u β i)) (hy : ∀ b, ∃ l, algebraMap L Ω l = y b) {x : Ω}
    (hx : x ∈ Subfield.closure (Set.range (elimAlg y u))) : IsAlgebraic L x := by
  have := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier Ω).injective
  have := (algebraMap L Ω).charZero
  have hQ : ∀ c, algebraMap AlgebraicClosureCarrier Ω c ∈ (algebraicClosure L Ω).toSubfield := fun c => mem_algebraicClosure_iff.2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).ringHom_of_comp_eq (Rat.castHom L) (algebraMap AlgebraicClosureCarrier Ω)
      (RingHom.injective _) (RingHom.ext_rat _ _))
  have hy' : ∀ b, y b ∈ algebraicClosure L Ω := fun b => (hy b).elim fun l e => e ▸ (algebraicClosure L Ω).algebraMap_mem l
  have le : adjoin AlgebraicClosureCarrier (Set.range y) ≤ (algebraicClosure L Ω).toSubfield.toIntermediateField hQ :=
    adjoin_le_iff.2 (Set.range_subset_iff.2 hy')
  refine mem_algebraicClosure_iff.1 ((Subfield.closure_le (t := (algebraicClosure L Ω).toSubfield)).2 ?_ hx)
  rintro _ ⟨_ | b | ⟨β, i⟩, rfl⟩
  exacts [one_mem (algebraicClosure L Ω), hy' b, mem_algebraicClosure_iff.2 (((alg β i).ringHom_of_comp_eq
    (S := algebraicClosure L Ω) (inclusion le).toRingHom (RingHom.id Ω) (RingHom.injective _) rfl).restrictScalars L)]
theorem valueNeZero_492 {D : Fin n → Derivation AlgebraicClosureCarrier Ω Ω} {u : Fin n → Ω} (h : aevalInProof_3 D u ≠ 0) (i) : u i ≠ 0 := fun e =>
  h (Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [e])
omit [Fintype B] in
theorem elimAlgNeZero {D : Fin n → Derivation AlgebraicClosureCarrier Ω Ω} {y : Fin n → Ω} (hy : ∀ a b, D a (y b) = if a = b then 1 else 0)
    {u : B → Fin n → Ω} (hu : ∀ β, aevalInProof_3 D (u β) ≠ 0) : ∀ o, elimAlg y u o ≠ 0
  | none => one_ne_zero
  | some (.inl b) => fun e : y b = 0 => by simpa [e] using hy b b
  | some (.inr p) => valueNeZero_492 (hu p.1) p.2
theorem sumIdentityLeHeight (hV : ArithmeticUnivCondition) (D : Fin n → Derivation AlgebraicClosureCarrier Ω Ω) (y : Fin n → Ω)
    (hy : ∀ a b, D a (y b) = if a = b then 1 else 0) (u : B → Fin n → Ω) (hu : ∀ β, aevalInProof_3 D (u β) ≠ 0)
    (alg : ∀ β i, IsAlgebraic (adjoin AlgebraicClosureCarrier (Set.range y)) (u β i)) (ε : ℝ) (hε : 0 < ε) :
    (∀ β, aevalInProof_3 D (u β) ∈ Subfield.closure (Set.range (elimAlg y u))) ∧
    ∃ G : Finset Ω, (∀ g ∈ G, g ∈ Subfield.closure (Set.range (elimAlg y u))) ∧ ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F]
      [NumberField F], Module.finrank ℚ F = d → ∀ z : Arithmetic.V.PointImpl Ω F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : Ω) ∈ z.A) →
        ∀ a b, sumIdentity_5 (fun w => Real.log (idealEqLog w)) (fun β => z.val (aevalInProof_3 D (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * Height.logHeight (fun o => z.val (elimAlg y u o)) + C * (1 + Real.log |(NumberField.discr F : ℝ)|) := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier Ω).injective
  obtain ⟨K, hK⟩ : ∃ K, K = Subfield.closure (Set.range (elimAlg y u)) := ⟨_, rfl⟩
  have hx : ∀ o, elimAlg y u o ∈ K := fun o => hK ▸ Subfield.subset_closure ⟨o, rfl⟩
  let x : _ → K := fun o => ⟨_, hx o⟩
  have st : ∀ a, ∀ g ∈ K, D a g ∈ K := fun a g hg => by
    obtain ⟨l, hl⟩ := Submodule.mem_one.1 (supportedMembership_2 ((D a).restrictScalars ℚ) (Set.range y)
      (K.toIntermediateField fun q => by simp) (Set.range_subset_iff.2 fun b => hx (some (.inl b))) 1
      (Set.forall_mem_range.2 fun b => Submodule.mem_one.2 ⟨if a = b then 1 else 0, by
        refine .trans ?_ (hy a b).symm; split_ifs <;> rfl⟩) hg
      (isAlgebraicInProof_54 _ y u alg (fun b => ⟨⟨y b, subset_adjoin _ _ ⟨b, rfl⟩⟩, rfl⟩) (hK.le hg)))
    exact (show (l : Ω) = D a g from hl) ▸ l.2
  obtain ⟨d, hd⟩ : ∃ d : Fin n → Derivation ℚ K K, ∀ a g, (d a g : Ω) = D a g := ⟨fun a => .mk'
    (AddMonoidHom.mk' (fun g : K => (⟨D a g, st a g g.2⟩ : K)) fun g g' => Subtype.ext ((D a).map_add g g')).toRatLinearMap
    fun g g' => Subtype.ext ((D a).leibniz g g'), fun _ _ => rfl⟩
  have valueEqZero_14 : ∀ a b, d a (x (some (.inl b))) = if a = b then 1 else 0 := fun a b => Subtype.ext (by
    refine (hd a _).trans ((hy a b).trans ?_); split_ifs <;> rfl)
  have ev : ∀ (c : Fin n → K) g, (∑ a, c a • d a) g = ∑ a, c a * d a g := fun c g => by
    rw [show ((∑ a, c a • d a : Derivation ℚ K K) : K → K) = ∑ a, ⇑(c a • d a) from
      map_sum Derivation.coeFnAddMonoidHom _ _, Finset.sum_apply]; rfl
  have li : LinearIndependent K d := Fintype.linearIndependent_iff.2 fun c h b => by
    simpa [h, valueEqZero_14] using (ev c (x (some (.inl b)))).symm
  have sp : ⊤ ≤ Submodule.span K (Set.range d) := fun δ _ => (Submodule.mem_span_range_iff_exists_fun K).2
    ⟨fun a => δ (x (some (.inl a))), Derivation.ext fun g => sub_eq_zero.1 ((Submodule.mem_bot _).1
      (supportedMembership_2 (∑ a, δ (x (some (.inl a))) • d a - δ) (Set.range fun b => x (some (.inl b))) ⊤ (fun _ _ => mem_top) ⊥
        (Set.forall_mem_range.2 fun b => by simp [ev, valueEqZero_14]) mem_top ((isAlgebraic_algebraMap_iff K.subtype.injective).1
          (isAlgebraicInProof_54 _ y u alg (fun b => ⟨⟨x (some (.inl b)), subset_adjoin _ _ ⟨b, rfl⟩⟩, rfl⟩) (hK.le g.2)))))⟩
  let e := (finSuccEquiv _).trans (Fintype.equivFin (Fin n ⊕ B × Fin n)).symm.optionCongr
  let P : AbcStatement.Pair :=
    { K := K, M := _, x := x ∘ e, x_zero := by simp [e]; rfl
      x_ne := fun b h => elimAlgNeZero hy hu (e b)    (congrArg Subtype.val h)
      hIntermediateFieldEqTop := eq_top_iff.2 fun g _ => by
        obtain ⟨g', h1, h2⟩ := (Subfield.closure_le (t := (adjoin ℚ (Set.range (x ∘ e))).toSubfield.map K.subtype)).2
          (Set.range_subset_iff.2 fun o => ⟨x o, subset_adjoin ℚ _ ⟨e.symm o, by simp⟩, rfl⟩) (hK.le g.2)
        exact Subtype.ext h2 ▸ h1
      n := n, aevalEqPolynomial := .mk li sp, r := 1, g := fun _ => 1, deg := fun _ => 0
      homogeneous := fun _ => isHomogeneous_one _ _
      proper := ⟨0, by rw [map_one]; exact one_ne_zero⟩ }
  have hJImpl : ∀ β, K.subtype (P.matrixDet fun i => x (some (.inr (β, i)))) = aevalInProof_3 D (u β) := fun β => by
    refine (K.subtype.map_det _).trans ((Matrix.det_transpose _).symm.trans (congrArg _ (Matrix.ext fun a i => ?_)))
    change K.subtype (Module.Basis.mk li sp a (x (some (.inr (β, i)))) / _) = _
    rw [Module.Basis.mk_apply, map_div₀]
    exact congrArg (· / u β i) (hd a _)
  obtain ⟨G, hG⟩ := hV P B (fun β i => x (some (.inr (β, i))))
    (fun β i h => valueNeZero_492 (hu β) i (congrArg Subtype.val h)) (fun β h => hu β (by rw [← hJImpl, h]; rfl)) ε hε
  refine ⟨fun β => by rw [← hJImpl]; exact hK.le (Subtype.prop _), Finset.image K.subtype G, fun g hg => ?_, fun d => (hG d trivial).imp
    fun C hC F _ _ hF z h1 h2 a b => ?_⟩
  · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hg
    exact hK.le g.2
  · have := hC F hF ⟨z.A.comap K.subtype, z.φ.comp (K.subtype.restrict _ _ fun _ h => h)⟩
      (fun g hg => h1 _ (Finset.mem_image_of_mem _ hg)) (fun q => h2 q) a b
    rw [← Height.logHeight_comp_equiv e]
    simp only [← hJImpl]
    exact this
theorem UltrafilterTendstoAtTopRepData.arithmeticEqRep (σ : UltrafilterTendstoAtTopRepData) (z : Arithmetic.V.PointImpl Ω σ.Q) (G : Finset Ω) (hG : ∀ g ∈ G, g ∈ z.A)
    (K : σ.I → modularFormCard) (hK : ∀ i, ∀ g ∈ G, σ.rep (z.val g) i ∈ (K i).F) : ∀ᶠ i in σ.U, ∃ z' : Arithmetic.V.PointImpl Ω (K i).F,
      (∀ q : ℚ, (q : Ω) ∈ z'.A) ∧ ∀ g ∈ G, g ∈ z'.A ∧ (z'.val g : AlgebraicClosureCarrier) = σ.rep (z.val g) i := by
  have := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier Ω).injective
  let ψ : MvPolynomial G ℤ →+* z.A := eval₂Hom (Int.castRingHom _) fun g => ⟨g, hG g g.2⟩
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian _ : (RingHom.ker (z.A.subtype.comp ψ)).FG)
  have e1 : (aeval fun g : G => z.val g).toRingHom.comp (MvPolynomial.map (Int.castRingHom AlgebraicClosureCarrier)) = z.φ.comp ψ :=
    ringHom_ext' (RingHom.ext_int _ _) fun g => by simp [ψ, Arithmetic.V.PointImpl.val, hG g g.2]
  filter_upwards [(eventually_all_finset s).2 fun P _ => σ.repEqAeval (fun g : G => z.val g)
    (MvPolynomial.map (Int.castRingHom AlgebraicClosureCarrier) P), σ.repEqZero_2] with i h e0
  let ev : MvPolynomial G ℤ →+* (K i).F := eval₂Hom (Int.castRingHom _) fun g => ⟨_, hK i g g.2⟩
  have e2 : (algebraMap (K i).F AlgebraicClosureCarrier).comp ev =
      (aeval fun g : G => σ.rep (z.val g) i).toRingHom.comp (MvPolynomial.map (Int.castRingHom AlgebraicClosureCarrier)) :=
    ringHom_ext' (RingHom.ext_int _ _) fun g => by simp [ev]
  have le : RingHom.ker (z.A.subtype.comp ψ) ≤ RingHom.ker ev := hs ▸ Submodule.span_le.2 fun P hP => by
    have h0 : ψ P = 0 := Subtype.ext (RingHom.mem_ker.1 (hs ▸ Submodule.subset_span hP : P ∈ RingHom.ker _))
    refine (map_eq_zero (algebraMap (K i).F AlgebraicClosureCarrier)).1 ((RingHom.congr_fun e2 P).trans ((h P hP).symm.trans ?_))
    rw [← e0]
    exact congrArg (σ.rep · i) ((RingHom.congr_fun e1 P).trans (by rw [RingHom.comp_apply, h0, map_zero]))
  obtain ⟨z', hz⟩ := SectionsConesFramesSeparatesData.mvPolynomialIdentity_10 (z.A.subtype.comp ψ) ev fun P h => le h
  refine ⟨z', fun q => (hz q q.num q.den (by simp) (by
    rw [map_intCast, map_natCast]; exact_mod_cast q.mul_den_eq_num)).1, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := hz g (X ⟨g, hg⟩) 1 (by simp) (by simp [ψ])
  exact ⟨h1, by simp [h2, ev]⟩
theorem aevalGt_17 (hV : ArithmeticUnivCondition) (D : Fin n → Derivation AlgebraicClosureCarrier Ω Ω) (y : Fin n → Ω)
    (hy : ∀ a b, D a (y b) = if a = b then 1 else 0) (u : B → Fin n → Ω) (hu : ∀ β, aevalInProof_3 D (u β) ≠ 0)
    (alg : ∀ β i, IsAlgebraic (adjoin AlgebraicClosureCarrier (Set.range y)) (u β i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ G : Finset Ω, (∀ g ∈ G, g ∈ Subfield.closure (Set.range (elimAlg y u))) ∧ ∀ (σ : UltrafilterTendstoAtTopRepData) (z : Arithmetic.V.PointImpl Ω σ.Q),
      (∀ g ∈ G, g ∈ z.A ∧ σ.MatrixDerivationCondition (z.val g)) → σ.RepMonoCondition (fun β => z.val (aevalInProof_3 D (u β))) (fun β i => z.val (u β i))
        (ENNReal.ofReal ε * σ.gam fun o => z.val (elimAlg y u o)) := by
  classical
  obtain ⟨hj, G, hG, hC⟩ := sumIdentityLeHeight hV D y hy u hu alg ε hε
  let x : _ ⊕ B → Ω := Sum.elim (elimAlg y u) fun β => aevalInProof_3 D (u β)
  have x0 : ∀ o, x o ≠ 0 := Sum.rec (elimAlgNeZero hy hu) hu
  have inlInProof : ∀ o, x o ∈ Subfield.closure (Set.range (elimAlg y u)) := Sum.rec (fun o => Subfield.subset_closure ⟨o, rfl⟩) hj
  obtain ⟨G', h1, h2, h3⟩ : ∃ G' : Finset Ω, (∀ g ∈ G', g ∈ Subfield.closure (Set.range (elimAlg y u))) ∧ G ⊆ G' ∧
      ∀ o, x o ∈ G' ∧ (x o)⁻¹ ∈ G' := by
    refine ⟨G ∪ (Finset.univ.image x ∪ Finset.univ.image fun o => (x o)⁻¹), fun g hg => ?_, Finset.subset_union_left,
      fun o => ?_⟩
    · simp only [Finset.mem_union, Finset.mem_image] at hg
      obtain hg | ⟨o, -, rfl⟩ | ⟨o, -, rfl⟩ := hg
      exacts [hG g hg, inlInProof o, inv_mem (inlInProof o)]
    · simp only [Finset.mem_union, Finset.mem_image]
      exact ⟨.inr (.inl ⟨o, Finset.mem_univ _, rfl⟩), .inr (.inr ⟨o, Finset.mem_univ _, rfl⟩)⟩
  refine ⟨G', h1, fun σ z hz => ?_⟩
  obtain ⟨⟨d, hd⟩, -, h4, -⟩ := σ.finrankEqLog_2 (fun g : G' => z.val g) fun g => (hz g g.2).2
  obtain ⟨C, hC⟩ := hC d
  refine ⟨fun i => ε * affineHeightImpl (fun o => σ.rep (z.val (elimAlg y u o)) i) + (|C| * Real.log
    |(NumberField.discr (modularFormCard.gen fun g : G' => σ.rep (z.val g) i).F : ℝ)| + |C|), ?_, (σ.addBound_164 _ _).trans ?_⟩
  · filter_upwards [hd, σ.arithmeticEqRep z G' (fun g hg => (hz g hg).1) (fun i => modularFormCard.gen fun g : G' => σ.rep (z.val g) i)
      fun i g hg => modularFormCard.genMembership (fun g : G' => σ.rep (z.val g) i) ⟨g, hg⟩] with i hd ⟨z', q1Impl, q2Impl⟩
    generalize (modularFormCard.gen fun g : G' => σ.rep (z.val g) i) = K at hd z' q1Impl q2Impl ⊢
    have nz : ∀ o, z'.val (x o) ≠ 0 := fun o => by
      rw [Arithmetic.V.PointImpl.val, dif_pos (q2Impl _ (h3 o).1).1]
      refine left_ne_zero_of_mul_eq_one (b := z'.φ ⟨_, (q2Impl _ (h3 o).2).1⟩) ?_
      rw [← map_mul, ← map_one z'.φ]
      exact congrArg _ (Subtype.ext (mul_inv_cancel₀ (x0 o)))
    refine ⟨K, fun β => z'.val (aevalInProof_3 D (u β)), fun β k => z'.val (u β k), fun β => (q2Impl _ (h3 (.inr β)).1).2.symm,
      fun β k => (q2Impl _ (h3 (.inl (some (.inr (β, k))))).1).2.symm, fun β => ⟨nz (.inr β),
        fun k => nz (.inl (some (.inr (β, k))))⟩, fun a b => (hC K.F hd z' (fun g hg => (q2Impl g (h2 hg)).1) q1Impl a b).trans ?_⟩
    have d1 : (1 : ℝ) ≤ Module.finrank ℚ K.F := by exact_mod_cast Module.finrank_pos
    have hLNonneg : 0 ≤ Real.log |(NumberField.discr K.F : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
    rw [show (fun o => σ.rep (z.val (elimAlg y u o)) i) = fun o => (z'.val (elimAlg y u o) : AlgebraicClosureCarrier) from
      funext fun o => (q2Impl _ (h3 (.inl o)).1).2.symm, affineHeightEqLogHeight_2, add_mul, mul_assoc, div_mul_cancel₀ _ (by linarith)]
    refine add_le_add le_rfl (le_trans ?_ (le_mul_of_one_le_right (by positivity) d1))
    nlinarith [le_abs_self C]
  · have a1 := σ.eNNRealBound_3 (C := 0) (g := fun i => affineHeightImpl fun o => σ.rep (z.val (elimAlg y u o)) i) zero_le_one hε.le
      (.of_forall fun i => ((one_mul _).trans (add_zero _).symm).le)
    have a2 := σ.eNNRealBound_3 (C := |C|) (g := fun i => Real.log |(NumberField.discr
      (modularFormCard.gen fun g : G' => σ.rep (z.val g) i).F : ℝ)|) zero_le_one (abs_nonneg C) (.of_forall fun i => (one_mul _).le)
    rw [ofReal_one, one_mul] at a1 a2
    rw [h4, mul_zero] at a2
    exact (add_le_add a1 a2).trans_eq (add_zero _)
theorem aevalIdentity_581 {b : MvPolynomial (Fin t) AlgebraicClosureCarrier} (hb : b ≠ 0) : ∃ (G : MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier) (e : ℕ), G ≠ 0 ∧
    G.IsHomogeneous e ∧ ∀ (L : Type) [CommRing L] [Algebra AlgebraicClosureCarrier L] (y : Fin (t + 1) → L), y 0 = 1 →
      aeval y G = aeval (y ∘ Fin.succ) b := by
  have h1 : ∀ (L : Type) [CommRing L] [Algebra AlgebraicClosureCarrier L] (y : Fin (t + 1) → L), y 0 = 1 → aeval y (∑ i ∈ Finset.range
      (b.totalDegree + 1), X 0 ^ (b.totalDegree - i) * rename Fin.succ (homogeneousComponent i b)) =
        aeval (y ∘ Fin.succ) b := fun L _ _ y hy => by
    conv_rhs => rw [← sum_homogeneousComponent b]
    simp only [map_sum, map_mul, map_pow, aeval_X, hy, one_pow, one_mul, aeval_rename]
  refine ⟨_, b.totalDegree, fun h0 => hb ?_, IsHomogeneous.sum _ _ _ fun i hi => ?_, h1⟩
  · have := h1 (MvPolynomial (Fin t) AlgebraicClosureCarrier) (Fin.cons 1 X) rfl
    rw [h0, map_zero] at this
    exact (aeval_X_left_apply b).symm.trans this.symm
  · have := (isHomogeneous_X_pow (R := AlgebraicClosureCarrier) (0 : Fin (t + 1)) (b.totalDegree - i)).mul
      ((homogeneousComponent_isHomogeneous i b).rename_isHomogeneous (f := Fin.succ))
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))] at this
theorem mvPolynomialEqAeval_31 {L : Type} [CommRing L] [Algebra AlgebraicClosureCarrier L] {y : Fin (t + 1) → L} (hy : y 0 = 1) (P : MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier) :
    aeval (y ∘ Fin.succ) (aeval (Fin.cons 1 X : Fin (t + 1) → MvPolynomial (Fin t) AlgebraicClosureCarrier) P) = aeval y P := by
  rw [comp_aeval_apply]
  exact congrArg (aeval · P) (funext (Fin.cases (by simp [hy]) fun j => by simp))
theorem aevalMemE_2 {τ : Type} (E : IntermediateField AlgebraicClosureCarrier Ω) {y : τ → Ω} (hy : ∀ i, y i ∈ E) (P : MvPolynomial τ AlgebraicClosureCarrier) :
    aeval y P ∈ E := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact E.algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy i)
theorem valuationLeValueGroup_4 {τ : Type} [Fintype τ] {O : ValuationSubring Ω} (hO : Over AlgebraicClosureCarrier O) {y : τ → Ω} (h1 : 1 ≤ valueGroupInProof O y)
    {P : MvPolynomial τ AlgebraicClosureCarrier} {m : ℕ} (hm : P.totalDegree ≤ m) : O.valuation (aeval y P) ≤ valueGroupInProof O y ^ m := by
  rw [aeval_def, eval₂_eq]
  refine O.valuation.map_sum_le fun α hα => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO _))).trans ((Finset.prod_le_prod' fun i _ =>
    (map_pow _ _ _).trans_le (pow_le_pow_left' (Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i)) _)).trans ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right' h1 ((le_totalDegree hα).trans hm)
theorem UltrafilterTendstoAtTopRepData.aevalInProof_44 (σ : UltrafilterTendstoAtTopRepData) {τ : Type} {y : τ → σ.Q} (hy : ∀ i, σ.MatrixDerivationCondition (y i)) (P Q : MvPolynomial τ AlgebraicClosureCarrier) :
    σ.MatrixDerivationCondition (aeval y P / aeval y Q) := σ.algebraicClosureLePow.elim fun E hE =>
  (hE _).1 (div_mem (aevalMemE_2 E (fun i => (hE _).2 (hy i)) P) (aevalMemE_2 E (fun i => (hE _).2 (hy i)) Q))
theorem aevalDistinct_36 (hV : ArithmeticUnivCondition) (f : B → Fin t → MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier)
    (hf : ∀ β, aeval (Fin.cons 1 X : Fin (t + 1) → MvPolynomial (Fin t) AlgebraicClosureCarrier) (mvPolynomialInProof_667 (f β)) ≠ 0) :
    ∃ (G : MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ ∀ (σ : UltrafilterTendstoAtTopRepData) (y : Fin (t + 1) → σ.Q),
      y 0 = 1 → (∀ a, σ.MatrixDerivationCondition (y a)) → aeval y G ≠ 0 → (∀ β i, aeval y (f β i) ≠ 0) ∧
        σ.RepMonoCondition (fun β => aeval y (mvPolynomialInProof_667 (f β)) / ∏ i, aeval y (f β i)) (fun β i => aeval y (f β i)) (σ.gam y) := by
  classical
  obtain ⟨D, hD⟩ := derivationEqAlgebraMap_4 (k := AlgebraicClosureCarrier) (Fin t)
  let ψ := IsScalarTower.toAlgHom AlgebraicClosureCarrier (MvPolynomial (Fin t) AlgebraicClosureCarrier) (FractionRing (MvPolynomial (Fin t) AlgebraicClosureCarrier))
  have inj : Function.Injective ψ := IsFractionRing.injective _ _
  obtain ⟨π, hπ⟩ : ∃ π : MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] MvPolynomial (Fin t) AlgebraicClosureCarrier, π = aeval (Fin.cons 1 X) := ⟨_, rfl⟩
  rw [← hπ] at hf
  have hy : ∀ a b, D a (ψ (X b)) = if a = b then 1 else 0 := fun a b => (hD a _).trans (by
    split_ifs with e
    · rw [e, pderiv_X_self, map_one]
    · rw [pderiv_X_of_ne (Ne.symm e), map_zero])
  have hd : ∀ a P, D a (ψ (π P)) = ψ (π (pderiv a.succ P)) := fun a P => by
    simp only [hπ, comp_aeval_apply]
    rw [aevalEqSum, Fin.sum_univ_succ]
    simp [-IsScalarTower.coe_toAlgHom', hy]
  have hJImpl : ∀ β, aevalInProof_3 D (fun i => ψ (π (f β i))) = ψ (π (mvPolynomialInProof_667 (f β))) / ∏ i, ψ (π (f β i)) := fun β => by
    simp only [aevalInProof_3, hd, div_eq_inv_mul, mvPolynomialInProof_667, AlgHom.map_det, ← Finset.prod_inv_distrib]
    exact Matrix.det_mul_row _ _
  have pairIdentity : ∀ β i, π (f β i) ≠ 0 := fun β i e => hf β (inj (by
    rw [mvPolynomialInProof_667, AlgHom.map_det, AlgHom.map_det, map_zero]
    exact Matrix.det_eq_zero_of_column_eq_zero i fun a => (hd a _).symm.trans (by rw [e, map_zero, map_zero])))
  have p0 : ∀ β, ∏ i, ψ (π (f β i)) ≠ 0 := fun β => Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero_iff _ inj).2 (pairIdentity β i)
  have hψ : ∀ P, ψ P = aeval (fun b => ψ (X b)) P := fun P => by rw [← comp_aeval_apply, aeval_X_left_apply]
  obtain ⟨m, hm⟩ := (Set.finite_range fun p : B × Fin t => (f p.1 p.2).totalDegree).bddAbove
  obtain ⟨G, -, hG⟩ := aevalGt_17 hV D (fun b => ψ (X b)) hy (fun β i => ψ (π (f β i)))
    (fun β => hJImpl β ▸ div_ne_zero ((map_ne_zero_iff _ inj).2 (hf β)) (p0 β)) (fun β i => isAlgebraic_algebraMap
      (⟨ψ (π (f β i)), by rw [hψ (π (f β i))]; exact aevalMemE_2 _ (fun b => subset_adjoin _ _ (Set.mem_range_self b)) _⟩ :
        adjoin AlgebraicClosureCarrier (Set.range fun b => ψ (X b)))) (1 / (m + 1 : ℕ)) (by positivity)
  choose nu de hde hn using IsFractionRing.div_surjective (A := MvPolynomial (Fin t) AlgebraicClosureCarrier)
    (K := FractionRing (MvPolynomial (Fin t) AlgebraicClosureCarrier))
  obtain ⟨G', e, h1, h2, h3⟩ := aevalIdentity_581 (b := (∏ g ∈ G, de g) * ∏ β, ∏ i, π (f β i)) (mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun g _ => nonZeroDivisors.ne_zero (hde g))
    (Finset.prod_ne_zero_iff.2 fun β _ => Finset.prod_ne_zero_iff.2 fun i _ => pairIdentity β i))
  refine ⟨G', e, h1, h2, fun σ y y0Impl hs h => ?_⟩
  have hp : ∀ P, aeval (y ∘ Fin.succ) (π P) = aeval y P := hπ ▸ mvPolynomialEqAeval_31 y0Impl
  simp only [h3 _ y y0Impl, map_mul, map_prod, hp, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at h
  obtain ⟨z, hz⟩ := SectionsConesFramesSeparatesData.mvPolynomialIdentity_10 ψ.toRingHom (aeval (y ∘ Fin.succ) : _ →ₐ[AlgebraicClosureCarrier] σ.Q).toRingHom fun P e => by
    rw [(map_eq_zero_iff _ inj).1 e, map_zero]
  replace hz : ∀ u a b, aeval (y ∘ Fin.succ) b ≠ 0 → u * ψ b = ψ a →
    u ∈ z.A ∧ z.val u = aeval (y ∘ Fin.succ) a / aeval (y ∘ Fin.succ) b := hz
  have z1Impl : ∀ P, z.val (ψ (π P)) = aeval y P := fun P => by simpa [hp] using (hz _ (π P) 1 (by simp) (by simp)).2
  have z2Impl : ∀ β, z.val (aevalInProof_3 D fun i => ψ (π (f β i))) = aeval y (mvPolynomialInProof_667 (f β)) / ∏ i, aeval y (f β i) := fun β => by
    simpa only [hp, map_prod] using (hz _ (π (mvPolynomialInProof_667 (f β))) (∏ i, π (f β i)) (by
      simpa only [hp, map_prod] using Finset.prod_ne_zero_iff.2 fun i _ => h.2 β i) (by
      rw [hJImpl, map_prod, div_mul_cancel₀ _ (p0 β)])).2
  obtain ⟨φ, q1Impl, q2Impl⟩ := hG σ z fun g hg => by
    obtain ⟨a1, a2⟩ := hz g (nu g) (de g) (h.1 g hg) ((eq_div_iff ((map_ne_zero_iff _ inj).2
      (nonZeroDivisors.ne_zero (hde g)))).1 (hn g).symm)
    exact ⟨a1, a2 ▸ σ.aevalInProof_44 (fun i => hs _) _ _⟩
  refine ⟨h.2, φ, by simpa only [z1Impl, z2Impl] using q1Impl, q2Impl.trans ?_⟩
  have hP : ∀ o, ∃ P : MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier, P.totalDegree ≤ m + 1 ∧
      elimAlg (fun b => ψ (X b)) (fun β i => ψ (π (f β i))) o = ψ (π P) := by
    rintro (_ | b | p)
    exacts [⟨1, by simp, by simp [elimAlg]⟩, ⟨X b.succ, by simp, by simp [elimAlg, hπ]⟩, ⟨_, (hm ⟨p, rfl⟩).trans m.le_succ, rfl⟩]
  have := σ.multiplicativeIff (fun o => z.val (elimAlg (fun b => ψ (X b)) (fun β i => ψ (π (f β i))) o)) y
    (fun e => by simpa [elimAlg] using (z1Impl 1).symm.trans ((congrArg z.val (by simp [elimAlg])).trans (congrFun e none))) 1 (m + 1)
    one_ne_zero fun O hO => by
      rw [map_one, one_mul, pow_one]
      refine Finset.sup_le fun o _ => ?_
      obtain ⟨P, a1, a2⟩ := hP o
      simp only [a2, z1Impl]
      exact valuationLeValueGroup_4 hO ((by rw [y0Impl, map_one] : 1 = O.valuation (y 0)).trans_le
        (Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ 0))) a1
  rw [Nat.cast_one, one_mul] at this
  refine (mul_le_mul_right this _).trans_eq ?_
  rw [← mul_assoc, ← ofReal_natCast, ← ofReal_mul (by positivity), one_div_mul_cancel (by positivity), ofReal_one, one_mul]
theorem valuationSubringIdentity_26 (hV : ArithmeticUnivCondition) (s : Finset (Fin t → MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier)) :
    ∃ (G : MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ ∀ (σ : UltrafilterTendstoAtTopRepData) (y : Fin (t + 1) → σ.Q),
      y 0 = 1 → (∀ a ∈ totalDegreeEqAeval y, σ.MatrixDerivationCondition a) → aeval y G ≠ 0 →
        σ.matrixInProof_133 {q | (∀ a, (σ.valuationSubringInProof_7 q).valuation (y a) = 1) → ∃ f ∈ s, (σ.valuationSubringInProof_7 q).valuation (aeval y (mvPolynomialInProof_667 f)) = 1 ∧
          (σ.valuationSubringInProof_7 q).valuation (∏ i, aeval y (f i)) ≤ (σ.valuationSubringInProof_7 q).valuation (σ.intermediateFieldRep q) ^ 2} ≤ (2 * t + 3 : ℕ) * σ.gam y := by
  classical
  have j0Impl : mvPolynomialInProof_667 (fun a : Fin t => (X a.succ : MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier)) = 1 :=
    (congrArg _ (Matrix.ext fun a b => by simp [Matrix.one_apply, Pi.single_apply, eq_comm])).trans Matrix.det_one
  let s' := (insert (fun a => X a.succ) s).filter fun f =>
    aeval (Fin.cons 1 X : Fin (t + 1) → MvPolynomial (Fin t) AlgebraicClosureCarrier) (mvPolynomialInProof_667 f) ≠ 0
  let β₀ : s' := ⟨_, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, by simp [j0Impl]⟩⟩
  obtain ⟨G, e, h1, h2, h3⟩ := aevalDistinct_36 hV (fun f : s' => f.1) fun f => (Finset.mem_filter.1 f.2).2
  refine ⟨G, e, h1, h2, fun σ y y0Impl hs h => ?_⟩
  obtain ⟨n0, hb⟩ := h3 σ y y0Impl (fun a => hs _ ⟨a, 0, by rw [y0Impl, div_one]⟩) h
  have n1 : ∀ a, y a ≠ 0 := Fin.cases (y0Impl ▸ one_ne_zero) fun a => by simpa [β₀] using n0 β₀ a
  have v : ∀ O : ValuationSubring σ.Q, valueGroupInProof O (fun _ : Unit => (1 : σ.Q)) = 1 := fun O => by simp [valueGroupInProof]
  have un : ∀ q ∉ {q | ∃ i, (σ.valuationSubringInProof_7 q).valuation (y i) ≠ valueGroupInProof (σ.valuationSubringInProof_7 q) y}, ∀ a, (σ.valuationSubringInProof_7 q).valuation (y a) = 1 := fun q hq a => by
    rw [not_not.1 fun e => hq ⟨a, e⟩, ← not_not.1 fun e => hq ⟨0, e⟩, y0Impl, map_one]
  have m1 := σ.matrixLeCard_7 y hs n1
  have prodEqMul := σ.gamBound_2 (a := fun _ : Unit => 1) y (fun e => one_ne_zero (congrFun e ())) hb 1 1 0
    (g := aeval y (mvPolynomialInProof_667 β₀.1) / ∏ i, aeval y (β₀.1 i)) (div_ne_zero (by simp [β₀, j0Impl])
      (Finset.prod_ne_zero_iff.2 fun i _ => n0 β₀ i)) {q | (∀ a, (σ.valuationSubringInProof_7 q).valuation (y a) = 1) ∧ ∃ f ∈ s,
        (σ.valuationSubringInProof_7 q).valuation (aeval y (mvPolynomialInProof_667 f)) = 1 ∧ (σ.valuationSubringInProof_7 q).valuation (∏ i, aeval y (f i)) ≤ (σ.valuationSubringInProof_7 q).valuation (σ.intermediateFieldRep q) ^ 2}
    _ (fun O _ => ⟨β₀, by rw [v, pow_one, pow_zero]⟩)
    (fun q hq => ⟨β₀, fun k => by simpa [β₀] using un q hq _, by rw [v, pow_one, pow_zero]⟩) fun q ⟨hu, f, hf, a1, a2⟩ => by
      have hf' : f ∈ s' := Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hf, fun e => by
        rw [← mvPolynomialEqAeval_31 y0Impl, e, map_zero, map_zero] at a1; exact zero_ne_one a1⟩
      refine ⟨⟨f, hf'⟩, ?_⟩
      rw [v, pow_one, pow_zero, mul_one, mul_one, map_div₀ _ (aeval y (mvPolynomialInProof_667 f)), a1, one_div, le_inv_mul_iff₀
        (zero_lt_iff.2 ((map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun i _ => n0 ⟨f, hf'⟩ i)))]
      simpa [β₀, j0Impl, hu] using a2
  simp only [UltrafilterTendstoAtTopRepData.gamEqZero, zero_add, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul] at prodEqMul
  refine (σ.matrixBound_72 _ _ fun q hq => or_iff_not_imp_right.2 fun e => ⟨un q e, hq (un q e)⟩).trans ((σ.matrixBound_71 _ _).trans
    ((add_le_add (prodEqMul.trans (add_le_add le_rfl m1)) m1).trans_eq ?_))
  rw [Fintype.card_fin]; push_cast; ring

structure Cone.RelativeInequalityAt (c : Cone AlgebraicClosureCarrier Ω t) {σ : UltrafilterTendstoAtTopRepData} (e : σ.Pt Ω) : Prop where
  mem : ∀ a ∈ c.E, a ∈ e.O
  unit : ∀ a, e.O.valuation (c.s a) = 1
  small : ∀ a ∈ c.E, σ.MatrixDerivationCondition (e.val a)
theorem submoduleMatrix_4.mvPolynomialIdentity_17 {σ : UltrafilterTendstoAtTopRepData} (e : σ.Pt Ω) {a b : Ω} (h : a / b ∈ e.O) (hb : e.O.valuation b = 1) :
    e.val b ≠ 0 ∧ e.val (a / b) = e.val a / e.val b := by
  have h1 : b ∈ e.O := (e.O.valuation_le_one_iff b).1 hb.le
  have h2 := (e.powIdentity_124 h1 h1 0).2.2.2.1.2 hb
  have h3 := (e.powIdentity_124 h h1 0).2.1
  rw [div_mul_cancel₀ _ fun e0 => by simp [e0] at hb] at h3
  exact ⟨h2, eq_div_of_mul_eq h2 h3.symm⟩
theorem Cone.RelativeInequalityAt.zMod_193 {c : Cone AlgebraicClosureCarrier Ω t} {σ : UltrafilterTendstoAtTopRepData} {e : σ.Pt Ω} (he : c.RelativeInequalityAt e) {x : Ω} (hx : x ∈ c.E) (h0 : x ≠ 0) :
    e.O.valuation x = 1 := by
  have := (submoduleMatrix_4.valuationIff_20 (x := 1) e.O h0).2 (he.mem _ (div_mem (one_mem _) hx))
  rw [map_one] at this
  exact le_antisymm ((e.O.valuation_le_one_iff x).2 (he.mem x hx)) this
theorem Cone.RelativeInequalityAt.hom {c : Cone AlgebraicClosureCarrier Ω t} {σ : UltrafilterTendstoAtTopRepData} {e : σ.Pt Ω} (he : c.RelativeInequalityAt e) {g : Ω} {m : ℤ} {a} (h : g / c.s a ^ m ∈ c.E) :
    g ∈ e.O ∧ e.val g = e.val (g / c.s a ^ m) * e.val (c.s a) ^ m := by
  have := (e.powIdentity_124 (he.mem _ h) ((e.O.valuation_le_one_iff _).1 (he.unit a).le) 0).2.2.2.2 m (he.unit a)
  rwa [div_mul_cancel₀ _ (zpow_ne_zero m (c.valueNeZero_33 a))] at this
theorem Cone.frames (hV : ArithmeticUnivCondition) (c : Cone AlgebraicClosureCarrier Ω t) {σ : UltrafilterTendstoAtTopRepData} {e : σ.Pt Ω} (he : c.RelativeInequalityAt e) {Λ : Type} [Finite Λ] (g : Λ → Ω)
    (m : Λ → ℤ) (h : ∀ i, g i / c.s 0 ^ m i ∈ c.E) (N : ℕ) : ∃ (B : Type) (_ : Fintype B) (j : B → σ.Q) (u : B → Fin t → σ.Q),
      σ.RepMonoCondition j u 0 ∧ ∀ O : ValuationSubring σ.Q, Over AlgebraicClosureCarrier O → ∀ (μ : O.ValueGroup) (ρ : B → O.ValueGroup),
      μ = valueGroupInProof O (e.val ∘ c.s) → (∀ β, ρ β = O.valuation (j β) * (μ / O.valuation (e.val (c.s 0))) ^ (t + 1)) →
      (∃ β, (∀ i, O.valuation (u β i) = 1) ∧ 1 ≤ ρ β ∧ ∀ i (l : List (Fin (t + 1))), l.length ≤ N →
        IsIntegral (Algebra.adjoin AlgebraicClosureCarrier (Set.range c.s)) (g i) →
          O.valuation (e.val (aevalEqPolynomial c.D l (g i))) ≤ ρ β ^ (2 * l.length) * μ ^ (m i - l.length)) ∧
      ∀ i, g i ≠ 0 → ∃ β, ∀ l : List (Fin (t + 1)), l.length ≤ N →
        O.valuation (e.val (aevalEqPolynomial c.D l (g i))) * μ ^ l.length ≤ ρ β ^ (2 * l.length) * O.valuation (e.val (g i)) := by
  obtain ⟨U, hU, hU'⟩ := c.idealMembership g m h N
  refine ⟨U, inferInstance, fun β => e.val (aevalInProof_3 (c.subMemSubmodule 0) β), fun β i => e.val (β.1 i), ?_, fun O hO μ ρ hμ hρ => ?_⟩
  · obtain ⟨y, hy⟩ : ∃ y : Fin t → Ω, y = fun b => c.s ((0 : Fin (t + 1)).succAbove b) / c.s 0 := ⟨_, rfl⟩
    have hp : ∀ o, elimAlg y (fun β : U => β.1) o ∈ c.E := by
      rintro (_ | b | p)
      exacts [c.E.one_mem, hy ▸ c.algebraMapMembership_2 _ _, (hU _ p.1.2).2 p.2]
    have h1 : ∀ i, c.s i / c.s 0 ∈ adjoin AlgebraicClosureCarrier (Set.range y) := fun i => by
      rcases Fin.eq_self_or_eq_succAbove 0 i with rfl | ⟨b, rfl⟩
      · rw [div_self (c.valueNeZero_33 0)]
        exact one_mem _
      · exact subset_adjoin _ _ ⟨b, by rw [hy]⟩
    have h2 : adjoin AlgebraicClosureCarrier (Set.range y) = adjoin AlgebraicClosureCarrier (totalDegreeEqAeval c.s) := by
      refine le_antisymm (adjoin.mono _ _ _ ?_) (adjoin_le_iff.2 ?_)
      · rintro _ ⟨b, rfl⟩
        exact ⟨_, _, by rw [hy]⟩
      · rintro _ ⟨i, j, rfl⟩
        have := div_mem (h1 i) (h1 j)
        rwa [div_div_div_cancel_right₀ (c.valueNeZero_33 0)] at this
    refine σ.wittVectorRep (c := σ.gam fun o => e.val (elimAlg y (fun β : U => β.1) o))
      (σ.finrankEqLog_2 _ fun o => he.small _ (hp o)).2.2.2 fun ε hε => ?_
    obtain ⟨G, hG, hG'⟩ := aevalGt_17 hV (c.subMemSubmodule 0) y (hy ▸ c.succAboveIdentity_2 0) (fun β : U => β.1) (fun β => (hU _ β.2).1)
      (fun β i => by rw [h2]; exact c.alg _ ((hU _ β.2).2 i)) ε hε
    have hle : ∀ x ∈ G, x ∈ c.E := fun x hx =>
      (Subfield.closure_le (t := c.E.toSubfield)).2 (Set.range_subset_iff.2 hp) (hG x hx)
    exact hG' σ ⟨e.O.toSubring, e.φ⟩ fun x hx => ⟨he.mem x (hle x hx), he.small x (hle x hx)⟩
  obtain ⟨ψ, hψ⟩ := e.toRingHomEqAlgebraMap c.E he.mem
  obtain ⟨O', hO', hc⟩ := e.comp O hO
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (e.val (c.s i))
  have hABound_4 : μ = O.valuation (e.val (c.s a)) := hμ.trans ha
  obtain ⟨⟨u, hu, p1, p2, p3Impl⟩, primrecGtPair⟩ := hU' O' hO' a fun b => (submoduleMatrix_4.valuationIff_20 O' (c.valueNeZero_33 a)).1
    ((hc _ _ ((e.O.valuation_le_one_iff _).1 (he.unit b).le) (he.unit a)).2
      (ha ▸ Finset.le_sup (f := fun i => O.valuation (e.val (c.s i))) (Finset.mem_univ b)))
  have hE : ∀ x ∈ c.E, ∀ z ∈ c.E, z ≠ 0 → O'.valuation x ≤ O'.valuation z →
      O.valuation (e.val x) ≤ O.valuation (e.val z) := fun x hx z hz h0 => (hc x z (he.mem x hx) (he.zMod_193 hz h0)).1
  have hmul : ∀ x ∈ c.E, ∀ z ∈ c.E, e.val (x * z) = e.val x * e.val z :=
    fun x hx z hz => (e.powIdentity_124 (he.mem x hx) (he.mem z hz) 0).2.1
  have hpowImpl : ∀ x ∈ c.E, ∀ n : ℕ, e.val (x ^ n) = e.val x ^ n := fun x hx n =>
    (hψ (⟨x, hx⟩ ^ n)).symm.trans ((map_pow ψ _ n).trans (congrArg (· ^ n) (hψ ⟨x, hx⟩)))
  have honeImpl : O.valuation (e.val 1) = 1 := by
    have : e.val 1 = 1 := (hψ 1).symm.trans (map_one ψ)
    rw [this, map_one]
  have heightLeFinrank : ∀ u (hu : u ∈ U), c.logHeightLeFinrank_2 u a ∈ c.E ∧ c.logHeightLeFinrank_2 u a ≠ 0 ∧ O.valuation (e.val (c.logHeightLeFinrank_2 u a)) = ρ ⟨u, hu⟩ := fun u hu => by
    have hj : aevalInProof_3 (c.subMemSubmodule 0) u ∈ c.E :=
      submoduleMatrix_4.aevalMemE (E := c.E.toSubfield) (fun b x hx => (c.intermediateFieldAlgebraicNumbers hx).1 0 _) (hU u hu).2
    have hr := pow_mem (c.algebraMapMembership_2 a 0) (t + 1)
    refine ⟨mul_mem hj hr, mul_ne_zero (hU u hu).1 (pow_ne_zero _ (div_ne_zero (c.valueNeZero_33 a) (c.valueNeZero_33 0))), ?_⟩
    rw [hρ, hABound_4, Cone.logHeightLeFinrank_2, hmul _ hj _ hr, hpowImpl _ (c.algebraMapMembership_2 a 0), (submoduleMatrix_4.mvPolynomialIdentity_17 e (he.mem _ (c.algebraMapMembership_2 a 0)) (he.unit 0)).2,
      map_mul, map_pow, map_div₀]
  refine ⟨⟨⟨u, hu⟩, fun i => ?_, ?_, fun i l hl hi => ?_⟩, fun i h0 => ?_⟩
  · have h0 : u i ≠ 0 := fun e0 => by simpa [e0] using p1 i
    exact le_antisymm ((hE _ ((hU u hu).2 i) _ c.E.one_mem one_ne_zero (by rw [p1, map_one])).trans honeImpl.le)
      (honeImpl.ge.trans (hE _ c.E.one_mem _ ((hU u hu).2 i) h0 (by rw [p1, map_one])))
  · obtain ⟨q1Impl, q2Impl, q3Impl⟩ := heightLeFinrank u hu
    exact honeImpl.ge.trans ((hE _ c.E.one_mem _ q1Impl q2Impl (by rwa [map_one])).trans q3Impl.le)
  · obtain ⟨q1Impl, q2Impl, q3Impl⟩ := heightLeFinrank u hu
    have := hE _ (c.powMembership_35 (h i) l a) _ (pow_mem q1Impl _) (pow_ne_zero _ q2Impl) (p3Impl i l hl hi)
    rw [hpowImpl _ q1Impl, map_pow, q3Impl] at this
    rw [(he.hom (c.powMembership_35 (h i) l a)).2, map_mul, map_zpow₀, ← hABound_4]
    exact mul_le_mul' this le_rfl
  · obtain ⟨u, hu, primrecGt⟩ := primrecGtPair i h0
    obtain ⟨q1Impl, q2Impl, q3Impl⟩ := heightLeFinrank u hu
    refine ⟨⟨u, hu⟩, fun l hl => ?_⟩
    have hg := c.powMembership_25 (h i) a
    have := hE _ (c.powMembership_35 (h i) l a) _ (mul_mem (pow_mem q1Impl _) hg)
      (mul_ne_zero (pow_ne_zero _ q2Impl) (div_ne_zero h0 (zpow_ne_zero _ (c.valueNeZero_33 a)))) (primrecGt l hl)
    rw [hmul _ (pow_mem q1Impl _) _ hg, hpowImpl _ q1Impl, map_mul, map_pow, q3Impl] at this
    have hμ0 : μ ≠ 0 := by
      rw [hABound_4]
      exact (map_ne_zero O.valuation).2 (submoduleMatrix_4.mvPolynomialIdentity_17 e (he.mem _ (c.algebraMapMembership_2 a a)) (he.unit a)).1
    rw [(he.hom (c.powMembership_35 (h i) l a)).2, (he.hom hg).2, map_mul, map_mul, map_zpow₀, map_zpow₀, ← hABound_4, mul_assoc,
      ← zpow_natCast μ, ← zpow_add₀ hμ0, sub_add_cancel, ← mul_assoc]
    exact mul_le_mul' this le_rfl
theorem relativeInequalityAtEqS (σ : UltrafilterTendstoAtTopRepData) (s : Fin (t + 1) → σ.Q) (h : ∀ a ∈ totalDegreeEqAeval s, σ.MatrixDerivationCondition a) (ht : algebraicIndependentEqZero AlgebraicClosureCarrier (totalDegreeEqAeval s) = t)
    (h0 : s ≠ 0) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicClosureCarrier Ω) (c : Cone AlgebraicClosureCarrier Ω t) (e : σ.Pt Ω), c.RelativeInequalityAt e ∧
      e.val ∘ c.s = s := by
  obtain ⟨D, hD⟩ := derivationEqAlgebraMap_4 (k := AlgebraicClosureCarrier) (Fin (t + 1))
  obtain ⟨f, hf⟩ : ∃ f, f = algebraMap (MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier) (FractionRing (MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier)) :=
    ⟨_, rfl⟩
  have hinj : Function.Injective f := hf ▸ IsFractionRing.injective _ _
  have hC : ∀ x : AlgebraicClosureCarrier, f (C x) = algebraMap AlgebraicClosureCarrier _ x := fun x => by
    rw [hf]
    exact (IsScalarTower.algebraMap_apply AlgebraicClosureCarrier (MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier) _ x).symm
  have logHeightLeFinrank : ∀ P, aeval (fun a => f (X a)) P = f P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C x => rw [aeval_C, hC]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X]
  obtain ⟨ξ, hξ⟩ : ∃ ξ : f.range →+* σ.Q, ∀ P, ξ (f.rangeRestrict P) = aeval s P := by
    have hb : Function.Bijective f.rangeRestrict := ⟨fun _ _ e => hinj (congrArg Subtype.val e), f.rangeRestrict_surjective⟩
    exact ⟨(aeval s : MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] σ.Q).toRingHom.comp (RingEquiv.ofBijective _ hb).symm.toRingHom,
      fun P => congrArg (aeval s) ((RingEquiv.ofBijective _ hb).symm_apply_apply P)⟩
  obtain ⟨O, hO, finiteIndexInProof, h1, h2⟩ := valuationIff_8 f.range ξ
  have h3 : ∀ P x (hx : x ∈ O), f P = x → finiteIndexInProof ⟨x, hx⟩ = aeval s P := by
    rintro P _ hx rfl
    exact (h1 (f.rangeRestrict P)).trans (hξ P)
  obtain ⟨e, he⟩ : ∃ e : σ.Pt (FractionRing (MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier)), ∀ P, f P ∈ e.O ∧ e.val (f P) = aeval s P :=
    ⟨⟨O, finiteIndexInProof, fun x => hO ⟨C x, hC x⟩, fun x => (h3 (C x) _ _ (hC x)).trans (aeval_C _ _), h2⟩,
      fun P => ⟨hO ⟨P, rfl⟩, (dif_pos (hO ⟨P, rfl⟩)).trans (h3 P _ _ rfl)⟩⟩
  have hunImpl : ∀ (m : ℕ) (P), P.IsHomogeneous m → P ≠ 0 → e.O.valuation (f P) = 1 := fun m P hP hP0 =>
    (e.powIdentity_124 (he P).1 (he P).1 0).2.2.2.1.1 (by rw [(he P).2]; exact aevalNeZero_19 ht h0 hP hP0)
  have hX : ∀ a, e.O.valuation (f (X a)) = 1 := fun a => hunImpl 1 _ (isHomogeneous_X _ a) (X_ne_zero a)
  have hmem : ∀ x ∈ adjoin AlgebraicClosureCarrier (totalDegreeEqAeval fun a => f (X a)), x ∈ e.O := fun x hx => by
    obtain ⟨m, P, Q, -, hQ, hAevalGtElim, rfl⟩ := submoduleMatrix_4.isHomogeneousNeAeval_2 _ hx
    rw [logHeightLeFinrank] at hAevalGtElim
    rw [logHeightLeFinrank, logHeightLeFinrank, ← submoduleMatrix_4.valuationIff_20 _ hAevalGtElim, hunImpl m Q hQ fun e0 => hAevalGtElim (by rw [e0, map_zero])]
    exact (e.O.valuation_le_one_iff _).2 (he P).1
  obtain ⟨ψ, hψ⟩ := e.toRingHomEqAlgebraMap _ hmem
  obtain ⟨F, hF⟩ := σ.algebraicClosureLePow
  refine ⟨_, inferInstance, inferInstance, ⟨fun a => f (X a), D, fun a b => ?_, _, subset_adjoin _ _,
    fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : adjoin AlgebraicClosureCarrier (totalDegreeEqAeval fun a => f (X a)))⟩, e, ⟨hmem, hX, fun x hx => ?_⟩,
    funext fun a => (he _).2.trans (aeval_X _ _)⟩
  · rw [hf, hD]
    by_cases hab : a = b
    · rw [hab, pderiv_X_self, map_one, if_pos rfl]
    · rw [pderiv_X_of_ne (Ne.symm hab), map_zero, if_neg hab]
  · have key : ∀ x (hx : x ∈ adjoin AlgebraicClosureCarrier (totalDegreeEqAeval fun a => f (X a))), ψ ⟨x, hx⟩ ∈ F := fun x hx => by
      induction hx using adjoin_induction with
      | mem x hx =>
        have hm := hmem x (subset_adjoin _ _ hx)
        obtain ⟨i, j, rfl⟩ := hx
        rw [hψ, hF]
        show σ.MatrixDerivationCondition (e.val (f (X i) / f (X j)))
        rw [(submoduleMatrix_4.mvPolynomialIdentity_17 e hm (hX j)).2, (he _).2, (he _).2, aeval_X, aeval_X]
        exact h _ ⟨i, j, rfl⟩
      | algebraMap x => exact (ψ.commutes x).symm ▸ F.algebraMap_mem x
      | add x z hx hz p1 p2 => exact (map_add ψ ⟨x, hx⟩ ⟨z, hz⟩).symm ▸ add_mem p1 p2
      | inv x hx p1 => exact (map_inv₀ ψ ⟨x, hx⟩).symm ▸ inv_mem p1
      | mul x z hx hz p1 p2 => exact (map_mul ψ ⟨x, hx⟩ ⟨z, hz⟩).symm ▸ mul_mem p1 p2
    exact (hF _).1 (hψ ⟨x, hx⟩ ▸ key x hx)
theorem valuationSubringLtGam (hV : ArithmeticUnivCondition) (A : Set (MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier)) (h1 : ∀ P ∈ A, ∃ m, P.IsHomogeneous m)
    (h2 : ∀ β, Prime β → ∃ P ∈ A, ¬ β ∣ P) : ∃ (G : MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ (σ : UltrafilterTendstoAtTopRepData) (y : Fin (t + 1) → σ.Q), y 0 = 1 → (∀ a ∈ totalDegreeEqAeval y, σ.MatrixDerivationCondition a) → aeval y G ≠ 0 →
        σ.matrixInProof_133 {q | (∀ a, (σ.valuationSubringInProof_7 q).valuation (y a) = 1) → ∀ P ∈ A, (σ.valuationSubringInProof_7 q).valuation (aeval y P) < 1} ≤
          (2 * t + 3 : ℕ) * σ.gam y := by
  classical
  obtain ⟨s, hs⟩ := mvPolynomialDistinct_18 A h1 h2
  obtain ⟨G, e, a1, a2, a3⟩ := valuationSubringIdentity_26 hV s
  refine ⟨G, e, a1, a2, fun σ y y0Impl hy h => ?_⟩
  have m := σ.matrixEqZero_115 (fun p : s × Fin t => aeval y (p.1.1 p.2)) fun p => by
    simpa using σ.aevalInProof_44 (fun a => hy _ ⟨a, 0, by rw [y0Impl, div_one]⟩) (p.1.1 p.2) 1
  refine (σ.matrixBound_72 _ _ fun q hq => or_iff_not_imp_right.2 fun e hu => ?_).trans ((σ.matrixBound_71 _ _).trans
    ((add_le_add (a3 σ y y0Impl hy h) m.le).trans_eq (add_zero _)))
  obtain ⟨p, hp, hp'⟩ := (σ.overValuationSubring q).isPrimeLeValuation fun a => ((σ.valuationSubringInProof_7 q).valuation_le_one_iff _).1 (hu a).le
  obtain ⟨f, hf, b1Impl, i, j, ijImpl, bi, bjImpl⟩ := hs p hp (fun P hP => (hp' P).2.1.2 (hq hu P hP)) ((hp' _).2.1.2 (by simp [y0Impl]))
  have l : ∀ i, f i ∈ p → (σ.valuationSubringInProof_7 q).valuation (aeval y (f i)) ≤ (σ.valuationSubringInProof_7 q).valuation (σ.intermediateFieldRep q) := fun i h =>
    (σ.valuationSubringBound_3 q).2.2 _ (not_not.1 fun e' => e ⟨(⟨f, hf⟩, i), e'⟩) ((hp' _).2.1.1 h)
  refine ⟨f, hf, (hp' _).2.2.1 b1Impl, ?_⟩
  rw [map_prod, pow_two]
  exact (Finset.prod_le_prod_of_subset_of_le_one' (Finset.subset_univ {i, j}) fun a _ _ => (hp' _).1).trans
    ((Finset.prod_pair ijImpl).trans_le (mul_le_mul' (l i bi) (l j bjImpl)))
end

end
end ValuationHeightToolkit
