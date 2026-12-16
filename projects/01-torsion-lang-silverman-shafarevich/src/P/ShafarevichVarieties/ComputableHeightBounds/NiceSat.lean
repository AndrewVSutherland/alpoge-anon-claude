import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.AlternantForms.SMemEval
import P.ShafarevichVarieties.ComputableHeightBounds.Split

set_option autoImplicit false
noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.RadicalMemColonTheory
variable {s N n d a b : ℕ}

theorem natDegreeNeEval {k : Type} [Field k] {f : AddSubmonoidSubmoduleCarrier N k} (p : f.IsHomogeneous 1) : ∃ c : Fin N → k, f = ∑ j, C (c j) * X j := by
  have p : f ∈ homogeneousSubmodule (Fin N) k 1 := p
  rw [homogeneousSubmodule_one_eq_span_X] at p
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 p
  exact ⟨c, by simp only [smul_eq_C_mul]⟩

theorem submoduleMemSubring (o : CramerGeneratesSolutionsGlobalData) {k : Type} [Field k] [CharZero k] {F : LieSubmoduleSubmoduleCondition_2 s N k} (aMemIntermediateField : ArithmeticActionMvPolynomial n d a b F) (Y : Matrix (Fin N) (Fin N) k)
    (h : ∀ f ∈ colLeSpan d F, f.IsHomogeneous d → arithmeticActionImpl Y f ∈ colLeSpan d F) : ∃ μ : k, Y = μ • (1 : Matrix (Fin N) (Fin N) k) := by
  obtain ⟨G, iooCarrier, hG⟩ := o.globalInProof_4 s N n d a b k F aMemIntermediateField
  have hh := fun j => (hG _).1 (Submodule.subset_span ⟨j, rfl⟩)
  have powBoundInProof_23 := (o.inrGt_2 s N d k G fun j => (hh j).2).2.2.2.2.2.2.2.1 Y
  choose c hc using fun j => matrixCondition_9.inrGtIdentity G j (G j) (sub_mem ((hG _).2 ⟨h _ (hh j).1 (hh j).2, matrixCondition_9.arithmeticActionIsHomogeneous Y (hh j).2 aMemIntermediateField.pos⟩) (Submodule.subset_span ⟨j, rfl⟩))
  simp only [add_sub_cancel, Function.update_eq_self] at hc
  simp only [hc, ← iooCarrier] at powBoundInProof_23
  have z : instMulActionInProof (Y + (-((∑ j, (1 + c j)) / (((s + 1) * d : ℕ) : k))) • 1) F = 0 := by
    rw [matrixCondition_9.addIdentity_524, ((o.aevalInProof s N k F).2.2.2.1 d aMemIntermediateField.valueEqZero_17).2.2.1, ← mul_assoc, ← map_mul, neg_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.mul_pos s.succ_pos aMemIntermediateField.pos).ne'), powBoundInProof_23,
      map_neg, neg_mul, map_sum, Finset.sum_mul, add_neg_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_one, add_mul, one_mul]
  generalize (∑ j, (1 + c j)) / (((s + 1) * d : ℕ) : k) = μ at z
  obtain ⟨I, hI⟩ := aMemIntermediateField.trans
  have := Matrix.eq_zero_of_mulVec_eq_zero hI (v := fun r => (Y + (-μ) • (1 : Matrix (Fin N) (Fin N) k)) r.1 r.2) (funext fun q =>
    ((o.aevalInProof s N k F).2.2.2.2.2.2.1 _ I q).symm.trans (by rw [z]; rfl))
  refine ⟨μ, ?_⟩
  rw [← add_neg_eq_zero, ← neg_smul]
  exact Matrix.ext fun i j => congrFun this (i, j)

theorem isPrimeIffEval (o : CramerGeneratesSolutionsGlobalData) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : LieSubmoduleSubmoduleCondition_2 s N k} (aMemIntermediateField : ArithmeticActionMvPolynomial n d a b F) : (colLeSpan d F).IsPrime := by
  obtain ⟨⟨hG, smImpl, -⟩, sp, ln, -⟩ := aMemIntermediateField.nice
  have sc := submoduleMemSubring o aMemIntermediateField
  have st := o.sat N k (gen (valueEqZero_11 d F))
  have genIdentity := (o.gen N k _ (valueEqZero_11 d F)).1 k (RingHom.id k)
  have fractionRingAlgebraMap := fun f => o.radical N _ k _ (valueEqZero_11 d F) smImpl f k (RingHom.id k)
  have hI : ∀ f ∈ colLeSpan d F, ∀ x, subringInProof_3 (gen (valueEqZero_11 d F)) (RingHom.id k) x → eval x f = 0 := fun f hf x hx => ((st.2.2.2.1 k _ x).1.2 hx).2 f hf
  obtain ⟨x₀, h₀⟩ : ∃ x, subringInProof_3 (gen (valueEqZero_11 d F)) (RingHom.id k) x := by
    by_contra hn
    obtain ⟨α, hα⟩ := support_nonempty.2 aMemIntermediateField.ne
    have := (Finset.mem_filter.1 (aMemIntermediateField.valueEqZero_17 hα)).2 0
    obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.trans_ne aMemIntermediateField.pos.ne')
    exact one_ne_zero (congrFun (sp k (RingHom.id k) (fun _ => 1) fun x hx => (hn ⟨x, hx⟩).elim) i)
  obtain ⟨P, e, u, pPImpl, le, hu, u₀, hs⟩ := split {x | subringInProof_3 (gen (valueEqZero_11 d F)) (RingHom.id k) x} (colLeSpan d F) hI (fun x x0 h => ⟨x0, fun f hf => h f (st.1 hf)⟩)
    (fun x hx c c0 => (genIdentity _).1.2 ⟨smul_ne_zero c0 hx.1, fun j => (mvPolynomialIdentity_2 (hG j) c x).trans (mul_eq_zero_of_left (((genIdentity x).1.1 hx).2 j) _)⟩) (fun x hx => by
      obtain ⟨ι, κ, h, h1, h2⟩ := smImpl k _ x hx
      have h3 : eval x h * eval x (adjugateEqPerm (valueEqZero_11 d F) ι κ) ≠ 0 := (map_mul (eval x) _ _).symm.trans_ne h2
      obtain ⟨P, pPImpl, hP⟩ := o.hMap_47 N _ k (valueEqZero_11 d F ∘ ι) κ x (fun i => ((genIdentity x).1.1 hx).2 _) (right_ne_zero_of_mul h3)
      refine ⟨P, pPImpl, fun f => (hP f).trans ⟨fun ⟨g, g1, g2⟩ => ⟨g, g1, st.1 (Ideal.span_mono (Set.range_comp_subset_range _ _) g2)⟩, fun ⟨g, g1, g2⟩ => ?_⟩⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
      obtain ⟨e, he⟩ := g2 l
      refine ⟨h * (X l ^ e * g), ?_, ?_⟩
      · rw [map_mul, map_mul, map_pow, eval_X]
        exact mul_ne_zero (left_ne_zero_of_mul h3) (mul_ne_zero (pow_ne_zero _ hl) g1)
      · rw [mul_assoc, mul_assoc]
        exact (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft _ h) (gen (valueEqZero_11 d F ∘ ι)))).2 (Set.forall_mem_range.2 h1) he) h₀
  have : ∀ i, ∃ c : Fin N → k, ∀ x, subringInProof_3 (gen (valueEqZero_11 d F)) (RingHom.id k) x → ∀ l, eval x (u l) * x i = x l ^ e * ∑ j, c j * x j := fun i => by
    obtain ⟨f, p, q⟩ := ln e (fun l => u l * X i) (fun l => (hu l).mul (isHomogeneous_X _ _)) fun l l' => fractionRingAlgebraMap _ fun x hx => by
      show eval x _ = 0
      rcases hs x hx with h | h
      · simp [h.2]
      · simp only [map_sub, map_mul, map_pow, eval_X, h]
        ring
    obtain ⟨c, rfl⟩ := natDegreeNeEval p
    exact ⟨c, fun x hx l => by simpa [sub_eq_zero] using hI _ (q l) x hx⟩
  choose Y hY using this
  have y0Impl : ∀ x, subringInProof_3 (gen (valueEqZero_11 d F)) (RingHom.id k) x → (∀ l, eval x (u l) = 0) → ∀ i, ∑ j, Y i j * x j = 0 := fun x hx h i => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    exact (mul_eq_zero.1 ((hY i x hx l).symm.trans (by rw [h, zero_mul]))).resolve_left (pow_ne_zero _ hl)
  have y1Impl : ∀ x, subringInProof_3 (gen (valueEqZero_11 d F)) (RingHom.id k) x → (∀ l, eval x (u l) = x l ^ e) → ∀ i, ∑ j, Y i j * x j = x i := fun x hx h i => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    exact mul_left_cancel₀ (pow_ne_zero e hl) ((hY i x hx l).symm.trans (by rw [h]))
  obtain ⟨μ, hμ⟩ := sc (.of Y) fun f hf hd => fractionRingAlgebraMap _ fun x hx => by
    have ev : eval x (arithmeticActionImpl (.of Y) f) = ∑ i, (∑ j, Y i j * x j) * eval x (pderiv i f) := by
      simp only [arithmeticActionImpl, map_sum, map_mul, eval_C, eval_X, Matrix.of_apply, Finset.sum_mul, mul_assoc]
    refine ev.trans ?_
    rcases hs x hx with h | h
    · simp [y0Impl x hx h.2]
    · have := congrArg (eval x) hd.sum_X_mul_pderiv
      simpa [y1Impl x hx h, hI f hf x hx] using this
  have algebraMapAddApply : ∀ (x : Fin N → k) i, ∑ j, Y i j * x j = μ * x i := fun x i => by
    have : ∀ j, Y i j = (μ • (1 : Matrix (Fin N) (Fin N) k)) i j := fun j => congrFun (congrFun hμ i) j
    simp [this, Matrix.one_apply]
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀.1
  have m0 : μ = 0 := (mul_eq_zero.1 ((algebraMapAddApply x₀ l).symm.trans (y0Impl x₀ h₀ u₀ l))).resolve_right hl
  have : colLeSpan d F = P := le_antisymm le fun p hp => fractionRingAlgebraMap p fun x hx => (hs x hx).elim (fun h => h.1 p hp) fun h =>
    (hx.1 (funext fun i => (y1Impl x hx h i).symm.trans ((algebraMapAddApply x i).trans (by rw [m0, zero_mul]; rfl)))).elim
  exact this ▸ pPImpl

theorem up (o : CramerGeneratesSolutionsGlobalData) {K L : Type} [Field K] [Field L] (ψ : K →+* L) (F : LieSubmoduleSubmoduleCondition_2 s N K) : colLeSpan d (map ψ F) = (colLeSpan d F).map (map ψ) := by
  letI := ψ.toAlgebra
  obtain ⟨⟨ε, -, hε⟩, -⟩ := o.valueEqZero_11 s N d
  have e : valueEqZero_11 d (map ψ F) = toAffinePoint ψ (valueEqZero_11 d F) := funext fun β => MvPolynomial.ext _ _ fun α => by rw [hε, toAffinePoint, coeff_map, coeff_map, hε]
  rw [colLeSpan, e, ((o.gen N K _ (valueEqZero_11 d F)).2.2.2 L ψ).1]
  exact (o.field N K L _).2.1
end ProjectiveVarieties.RadicalMemColonTheory

namespace ProjectiveVarieties
open RadicalMemColonTheory
theorem irredInProof_5 : CramerGeneratesSolutionsGlobalData → IrredImpl := by
  intro o s N n d a b K _ _ F aMemIntermediateField
  have st := o.sat N K (gen (valueEqZero_11 d F))
  refine ⟨fun f => ⟨fun h => st.2.2.1 _ (Ideal.span_mono ?_) h, fun h => st.2.1.le ((o.sat N K _).2.2.1 _ (Ideal.span_le.2 fun g hg => hg.1) h)⟩, fun k _ φ => ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨st.1 (Ideal.subset_span ⟨j, rfl⟩), aMemIntermediateField.nice.1.1 j⟩
  · haveI : CharZero k := charZero_of_injective_ringHom φ.injective
    have g1 := ((o.globalInProof s N n d a b K F).2 k φ).2 aMemIntermediateField
    have g2 := ((o.globalInProof s N n d a b k _).2 _ (algebraMap k (AlgebraicClosure k))).2 g1
    have s1 := o.sat N k (gen (valueEqZero_11 d (map φ F)))
    refine ⟨colLeSpan d (map φ F), ?_, fun f => ?_, fun f hf p => ?_⟩
    · have := isPrimeIffEval o g2
      rw [up o] at this
      rw [← (o.field N k (AlgebraicClosure k) (colLeSpan d (map φ F))).1]
      exact Ideal.comap_isPrime _ _
    · rw [← up o]
      exact ⟨fun h => s1.2.1.ge h, fun h => s1.2.1.le h⟩
    · obtain ⟨c, rfl⟩ := natDegreeNeEval p
      have := g1.nice.2.1 _ (algebraMap k (AlgebraicClosure k)) (fun i => algebraMap k _ (c i)) fun x hx => by
        have := ((s1.2.2.2.1 _ _ x).1.2 hx).2 _ hf
        simpa [eval₂_sum] using this
      exact Finset.sum_eq_zero fun i _ => by rw [(map_eq_zero _).1 (congrFun this i), map_zero, zero_mul]
  · obtain ⟨e, γ, h⟩ := aMemIntermediateField.nice.1.2.2
    exact ⟨e, γ, (st.2.2.2.2.2.1 n a b e γ).2 h⟩
theorem irredInProof_6 : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → IrredImpl := fun o _ => irredInProof_5 o
end ProjectiveVarieties
