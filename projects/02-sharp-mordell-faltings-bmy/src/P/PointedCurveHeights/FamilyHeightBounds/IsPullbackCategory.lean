import P.PointedCurveHeights.FamilyHeightBounds.RestrictAtlas

namespace Arithmetic.SmoothCurve.FamilyHeightBounds
open CategoryTheory AlgebraicGeometry NodalFamilyLemmas NodalFamily IntermediateField

namespace backPoint
variable {E K : Type} [Field E] [Field K] [Algebra E K] {W W' : ValuationSubring K} {s s' : K} {a a' : E}

theorem zModIff (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) : s ∈ W := by
  simpa using add_mem ((W.valuation_le_one_iff _).1 h.le) (o a)

theorem mul (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) (h' : W.valuation (s' - algebraMap E K a') < 1) :
    W.valuation (s * s' - algebraMap E K (a * a')) < 1 := by
  rw [show s * s' - algebraMap E K (a * a') = s * (s' - algebraMap E K a') + algebraMap E K a' * (s - algebraMap E K a) by
    rw [map_mul]; ring]
  refine W.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (zModIff o h))).trans_lt h',
    (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (o _))).trans_lt h]

theorem valuationLtOne_102 (n : s ≠ 0) (h : s⁻¹ ∈ W) : ¬ W.valuation s < 1 := fun e => by
  have := (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 h)).trans_lt e
  rw [← map_mul, inv_mul_cancel₀ n, map_one] at this
  exact this.false

theorem valuationStrictBound_2 (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) : W.valuation s < 1 ↔ a = 0 := by
  refine ⟨fun e => by_contra fun n => valuationLtOne_102 (W := W) (s := algebraMap E K a) (by simpa using n)
    (by simpa using o a⁻¹) ?_, fun e => by simpa [e] using h⟩
  simpa using W.valuation.map_sub_lt e h

theorem eq (o : Over E W) (o' : Over E W') (S : Set K)
    (h : ∀ s ∈ S, ∃ a, W.valuation (s - algebraMap E K a) < 1 ∧ W'.valuation (s - algebraMap E K a) < 1)
    (l : ∀ f ∈ W', ∃ s ∈ Algebra.adjoin E S, s ≠ 0 ∧ s⁻¹ ∈ W' ∧ s * f ∈ Algebra.adjoin E S) : W = W' := by
  have H : ∀ s ∈ Algebra.adjoin E S, ∃ a, W.valuation (s - algebraMap E K a) < 1 ∧
      W'.valuation (s - algebraMap E K a) < 1 := fun s hs => by
    induction hs using Algebra.adjoin_induction with
    | mem s hs => exact h s hs
    | algebraMap a => exact ⟨a, by simp, by simp⟩
    | add s s' _ _ h h' =>
      obtain ⟨a, h1, h2⟩ := h
      obtain ⟨a', k1Impl, k2Impl⟩ := h'
      refine ⟨a + a', ?_⟩
      rw [map_add, add_sub_add_comm]
      exact ⟨W.valuation.map_add_lt h1 k1Impl, W'.valuation.map_add_lt h2 k2Impl⟩
    | mul s s' _ _ h h' =>
      obtain ⟨a, h1, h2⟩ := h
      obtain ⟨a', k1Impl, k2Impl⟩ := h'
      exact ⟨a * a', mul o h1 k1Impl, mul o' h2 k2Impl⟩
  have k : ∀ f ∈ W', f ∈ W ∧ (W'.valuation f < 1 → W.valuation f < 1) := fun f hf => by
    obtain ⟨s, hs, n, u, r⟩ := l f hf
    obtain ⟨a, h1, h2⟩ := H s hs
    obtain ⟨c, k1Impl, k2Impl⟩ := H _ r
    have e : W.valuation (s * f) = W.valuation f := by
      rw [map_mul, le_antisymm ((W.valuation_le_one_iff _).2 (zModIff o h1))
        (le_of_not_gt fun e => valuationLtOne_102 n u ((valuationStrictBound_2 o' h2).2 ((valuationStrictBound_2 o h1).1 e))), one_mul]
    rw [← W.valuation_le_one_iff, ← e, W.valuation_le_one_iff]
    refine ⟨zModIff o k1Impl, fun v => (valuationStrictBound_2 o k1Impl).2 ((valuationStrictBound_2 o' k2Impl).1 ?_)⟩
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W'.valuation_le_one_iff _).2 (zModIff o' h2))).trans_lt v
  refine le_antisymm (fun g hg => by_contra fun n => ?_) fun f hf => (k f hf).1
  have g0Impl : g ≠ 0 := by rintro rfl; exact n (zero_mem _)
  refine valuationLtOne_102 (inv_ne_zero g0Impl) (by rwa [inv_inv]) ((k _ ((W'.mem_or_inv_mem g).resolve_left n)).2 ?_)
  rw [← W'.valuation_le_one_iff, not_le] at n
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ n

end backPoint

theorem backPoint : SpecConditionCondition_12 := by
  intro b Φ E _ _ φ
  obtain ⟨p1, p2, p3Impl⟩ := b.restrictInProof_5 E φ.C
  obtain ⟨r1, r2⟩ := b.restrictInProof_6 _ _ φ.i
  obtain ⟨⟨τ, hτ, -⟩, e, he⟩ := b.dimensionInProof_2 E φ.C
  have back : ∀ (x : φ.C.Point) W, W.toSubring = localRing x.valuationLtOne_4 → SpecialisesImpl φ.q W (x.1 ≫ φ.i) := fun x W h => by
    refine ⟨fun a => h.ge (p2 a _), fun f a hf => ?_⟩
    obtain ⟨f', h1, -, -, h2⟩ := r2 x.valuationLtOne_4 f (hf.imp fun _ e => e.1)
    exact ⟨f', h1, ((b.evalEqZero_6 E φ.C _ W h).1 _).1 ((p3Impl x f' a).1 ((h2 E x.1 a rfl).1 hf))⟩
  refine ⟨⟨by rw [Category.assoc, φ.isPullback.w, ← Category.assoc, p1], ?_, ⟨⟨τ, hτ⟩⟩, (b.restrictInProof_33 Φ E φ).2⟩,
    fun x y h => Subtype.ext (φ.isPullback.hom_ext h (by rw [x.2, y.2])), fun p => ⟨fun h =>
      ⟨⟨φ.isPullback.lift p (𝟙 _) (by rw [h, Category.id_comp]), φ.isPullback.lift_snd _ _ _⟩,
        φ.isPullback.lift_fst _ _ _⟩, ?_⟩, fun x W => ⟨fun h => ?_, back x W⟩⟩
  · obtain ⟨χ, hχ⟩ := Φ.exists_etaleChart (comapAlgebraMap φ.q)
    obtain ⟨t, ρ, h⟩ := (b.restrictInProof_18 Φ E φ χ.tocardCharZero).1 hχ
    rw [eq_top_iff, ← ((b.restrictInProof_18 Φ E φ χ.tocardCharZero).2 t ρ h).1.2]
    exact adjoin.mono _ _ _ (by rintro _ ⟨a, rfl⟩; exact ⟨_, h.2.2 a⟩)
  · rintro ⟨x, rfl⟩
    rw [Category.assoc, φ.isPullback.w, ← Category.assoc, x.2, Category.id_comp]
  obtain ⟨χ, hχ⟩ := Φ.exists_etaleChart (φ.i x.valuationLtOne_4)
  have g : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ χ.U := (genericPoint_specializes x.valuationLtOne_4).mem_open (φ.i ⁻¹ᵁ χ.U).2 hχ
  obtain ⟨t, ρ, k⟩ := (b.restrictInProof_18 Φ E φ χ.tocardCharZero).1 (r1.symm.subst (motive := (· ∈ χ.U)) g)
  obtain ⟨-, k1Impl, k2Impl, -⟩ := (b.restrictInProof_18 Φ E φ χ.tocardCharZero).2 t ρ k
  have h' := back x _ (he x.valuationLtOne_4).1
  obtain ⟨ψ, hψ, -⟩ := (b.restrictInProof Φ.X _ φ.q).1
  have un : ∀ f z z', Value φ.q f z → Value φ.q f z' → z = z' := fun f z z' h h' =>
    ((hψ _ _).1 h).2.symm.trans ((hψ _ _).1 h').2
  rw [backPoint.eq h.1 h'.1 (Set.range ρ) ?_ fun f hf => ?_, (he _).1]
  · rintro _ ⟨c, rfl⟩
    obtain ⟨d, hd⟩ := ((b.restrictInProof_2 Φ.X).2.2 _ χ.mem c _ hχ).1
    obtain ⟨w, w1Impl, w2Impl⟩ := h.2 (χ.ι c) _ ⟨d, hd, rfl⟩
    obtain ⟨w', submoduleExpSym, submoduleInProof_20⟩ := h'.2 (χ.ι c) _ ⟨d, hd, rfl⟩
    exact ⟨_, un _ _ _ w1Impl (k.2.2 c) ▸ w2Impl, un _ _ _ submoduleExpSym (k.2.2 c) ▸ submoduleInProof_20⟩
  · obtain ⟨s, s1, s2, s3Impl, s4Impl⟩ := ((b.sections' E φ.C.X φ.C.hom _ g).2.2 k1Impl).1 x.valuationLtOne_4 hχ f ((he _).1.le hf)
    exact ⟨s, k2Impl.ge s1, s2, (he _).1.ge s3Impl, k2Impl.ge s4Impl⟩

end Arithmetic.SmoothCurve.FamilyHeightBounds
