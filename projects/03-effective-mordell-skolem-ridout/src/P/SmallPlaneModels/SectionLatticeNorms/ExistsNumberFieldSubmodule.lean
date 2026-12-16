module
public import P.SmallPlaneModels.SectionLatticeNorms.SubmoduleInfinitePlacePosHPPData
public import P.SmallPlaneModels.ReducedLatticeBases.LamDiscrHbHlift

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain AbcStatement

namespace Arithmetic.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
  {m M : ℕ} {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {b : Fin m → K}

omit [NumberField F] in
private theorem valueNonneg_201 (haddImpl : ∀ v s t, N v (s + t) ≤ N v s + N v t)
    (hsmulImpl : ∀ v (a : F) s, N v (a • s) = v a * N v s) (v : InfinitePlace F) (s : K) : 0 ≤ N v s := by
  have h0 : N v 0 = 0 := by simpa using hsmulImpl v 0 s
  have h1 : v (-1 : F) = 1 := by
    show v.1 (-1) = 1
    simp
  have hneg : N v (-s) = N v s := by simpa [h1] using hsmulImpl v (-1) s
  have := haddImpl v s (-s)
  rw [add_neg_cancel, h0, hneg] at this
  linarith

omit [NumberField F] in
private def basisInProof_6 (h : SubmoduleInfinitePlacePosHPPData E Λ N M b) : Basis (Fin m) F E :=
  (Basis.span h.linearIndependent).map (LinearEquiv.ofEq _ _ h.span_eq)

omit [NumberField F] in
private theorem basisIdentity_6 (h : SubmoduleInfinitePlacePosHPPData E Λ N M b) (a : Fin m) :
    (basisInProof_6 h a : K) = b a := by
  simp [basisInProof_6, Basis.span_apply]

omit [NumberField F] in
private theorem basisIdentity_5 (h : SubmoduleInfinitePlacePosHPPData E Λ N M b) (s : E) :
    (s : K) = ∑ i, (basisInProof_6 h).repr s i • b i := by
  calc (s : K) = ((∑ i, (basisInProof_6 h).repr s i • basisInProof_6 h i : E) : K) := by
        rw [(basisInProof_6 h).sum_repr]
    _ = _ := by simp only [Submodule.coe_sum, Submodule.coe_smul, basisIdentity_6]

private def toFunAddLe (h : SubmoduleInfinitePlacePosHPPData E Λ N M b) (haddImpl : ∀ v s t, N v (s + t) ≤ N v s + N v t)
    (hsmulImpl : ∀ v (a : F) s, N v (a • s) = v a * N v s) : MatrixPosDefCondition_2.NumberFieldToFunInfinitePlaceData F E where
  toFun v s := N v s
  add_le v s t := haddImpl v s t
  smul v a s := hsmulImpl v a s
  bounded f w := by
    set e := basisInProof_6 h
    refine ⟨M * ∑ i, w (f (e i)), fun s => ?_⟩
    have hN := valueNonneg_201 haddImpl hsmulImpl w s
    have hf : f s = ∑ i, e.repr s i * f (e i) := by
      conv_lhs => rw [← e.sum_repr s]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    calc w (f s) = w (∑ i, e.repr s i * f (e i)) := by rw [hf]
      _ ≤ ∑ i, w (e.repr s i) * w (f (e i)) := by
          refine (w.1.sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          exact map_mul w.1 _ _
      _ ≤ ∑ i, (M * N w s) * w (f (e i)) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [basisIdentity_5 h s]
          exact h.sumBound_7 w _ i
      _ = (M * ∑ i, w (f (e i))) * N w s := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring

private def submoduleInProof_421 (E : Submodule F K) (Λ : Submodule (𝓞 F) K) : Submodule (𝓞 F) E :=
  Λ.comap (E.subtype.restrictScalars (𝓞 F))

private theorem submoduleInProof_380 (h : SubmoduleInfinitePlacePosHPPData E Λ N M b) : (submoduleInProof_421 E Λ).FG := by
  set e := basisInProof_6 h
  have hM : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  refine (Submodule.fg_span (Set.finite_range fun a => (M : F)⁻¹ • e a)).of_le fun s hs => ?_
  have hSummableIdentity_2 : ∑ i, e.repr s i • b i ∈ Λ := basisIdentity_5 h s ▸ hs
  choose z hz using h.integral (e.repr s) hSummableIdentity_2
  have hs' : s = ∑ a, z a • ((M : F)⁻¹ • e a) := by
    conv_lhs => rw [← e.sum_repr s]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← algebraMap_smul F (z a), smul_smul]
    congr 1
    have hza : algebraMap (𝓞 F) F (z a) = (M : F) * e.repr s a := hz a
    rw [hza]
    field_simp
  rw [hs']
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private theorem submoduleEqTop_15 (h : SubmoduleInfinitePlacePosHPPData E Λ N M b) :
    Submodule.span F (submoduleInProof_421 E Λ : Set E) = ⊤ := by
  set e := basisInProof_6 h
  have hM : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  have hmem : (M : F) • e a ∈ submoduleInProof_421 E Λ := by
    change ((M : F) • (e a : K)) ∈ Λ
    rw [basisIdentity_6]
    exact h.smul_mem a
  have := Submodule.smul_mem (Submodule.span F (submoduleInProof_421 E Λ : Set E)) (M : F)⁻¹
    (Submodule.subset_span hmem)
  rwa [smul_smul, inv_mul_cancel₀ hM, one_smul] at this

theorem existsNumberFieldSubmodule : ∃ c : ℕ → ℕ → ℕ,
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (m M : ℕ) (E : Submodule F K)
      (Λ : Submodule (𝓞 F) K) (N : InfinitePlace F → K → ℝ) (b : Fin m → K), SubmoduleInfinitePlacePosHPPData E Λ N M b →
      (∀ v s t, N v (s + t) ≤ N v s + N v t) → (∀ v (a : F) s, N v (a • s) = v a * N v s) →
      ∃ (f : Fin m → K) (lam : Fin m → ℝ), SubmoduleInfinitePlaceLamNormLeData E Λ N
        (c m (finrank ℚ F) * ((discr F).natAbs : ℝ) ^ c m (finrank ℚ F)) f lam := by
  obtain ⟨c₀, hc₀⟩ := MatrixPosDefCondition_2.lamDiscrHbHlift
  refine ⟨c₀, fun F K _ _ _ _ m M E Λ N b h haddImpl hsmulImpl => ?_⟩
  have : FiniteDimensional F E := Module.Finite.of_basis (basisInProof_6 h)
  have hm : finrank F E = m := by simpa using Module.finrank_eq_card_basis (basisInProof_6 h)
  obtain ⟨b', lam, N₀, C, hmem, -, hN₀, hint, hnorm, hcoord, hLeOfDvdIdentity_2, hCLeSetoidSmul⟩ :=
    hc₀ F E (toFunAddLe h haddImpl hsmulImpl) (submoduleInProof_421 E Λ) (submoduleInProof_380 h) (submoduleEqTop_15 h)
  subst hm
  refine ⟨fun a => (b' a : K), lam, ⟨?_, ?_, fun a => hmem a, ?_, fun v a => hnorm a v, ?_⟩⟩
  · exact b'.linearIndependent.map' E.subtype (Submodule.ker_subtype E)
  · have he : (fun a => (b' a : K)) = E.subtype ∘ b' := rfl
    rw [he, Set.range_comp, Submodule.span_image, b'.span_eq, Submodule.map_subtype_top]
  · refine ⟨N₀, hN₀, hLeOfDvdIdentity_2, fun s hs => ?_⟩
    set s' : E := ⟨s, h.subset s hs⟩
    have hs' : s' ∈ submoduleInProof_421 E Λ := hs
    refine ⟨fun a => ⟨(N₀ : F) * b'.repr s' a, hint s' hs' a⟩, ?_⟩
    calc (N₀ : F) • s = (N₀ : F) • (s' : K) := rfl
      _ = _ := by
        conv_lhs => rw [← b'.sum_repr s']
        rw [Submodule.coe_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Submodule.coe_smul, smul_smul]
        rfl
  · intro v x a
    have key := hcoord a v (∑ i, x i • b' i)
    rw [b'.repr_sum_self] at key
    have hsum : ((∑ i, x i • b' i : E) : K) = ∑ i, x i • (b' i : K) := by
      rw [Submodule.coe_sum]
      rfl
    calc v (x a) * lam a ≤ C * N v (∑ i, x i • (b' i : K)) := by rw [← hsum]; exact key
      _ ≤ _ := mul_le_mul_of_nonneg_right hCLeSetoidSmul (valueNonneg_201 haddImpl hsmulImpl v _)

end Arithmetic.CurveReduction
