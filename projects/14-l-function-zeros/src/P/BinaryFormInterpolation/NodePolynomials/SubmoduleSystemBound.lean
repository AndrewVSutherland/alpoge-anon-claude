module

public import P.BinaryFormInterpolation.NodePolynomials.RelIdentity

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.InfEqRightPadicValIntTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry Matrix
open scoped ENNReal

variable {A : ArithmeticGaussianGeometry} {ι J κ : Type} [Fintype ι] [Fintype J] [Fintype κ] [DecidableEq ι] [DecidableEq J]

theorem selEqOne_4 (v : J) :
    selImpl ℤ (fun i : ι => (i, v)) * (selImpl ℤ (fun i : ι => (i, v)))ᵀ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, v)]
  · by_cases h : i = i' <;> simp [selImpl, Matrix.transpose_apply, h]
  · intro b _ hb
    simp [selImpl, Matrix.transpose_apply, hb]
  · simp

theorem matrixIdentity_475 (c : ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (c • t) = (c : ℚ) • intMatrixCast ℚ t := by
  ext i j
  simp [intMatrixCast, Matrix.map_apply, Matrix.smul_apply]

theorem matrixEqSel_3 {μ : Type} (f : μ → ι) : intMatrixCast ℚ (selImpl ℤ f) = selImpl ℚ f := by
  ext i j
  by_cases h : j = f i <;> simp [intMatrixCast, selImpl, h]

theorem matrixIdentity_1314 {μ : Type} (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t := by
  ext i j
  simp [intMatrixCast, Matrix.mul_apply]

theorem submoduleSystemBound_21 (c : ℤ) (v : J) (T : J → A.M.Sub ι) :
    (SubmoduleSystem.Sub.pi T).map (intMatrixCast ℚ (c • selImpl ℤ (fun i : ι => (i, v)))) ≤ T v := by
  rw [matrixIdentity_475, matrixEqSel_3, SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  rw [actIdentity, arithmeticActionIdentity_7]
  exact (T v).1.smul_mem _ (SubmoduleSystem.Sub.submoduleSystemIff.1 hx v)

theorem matrixLeSubmoduleSystem (v : J) (T : J → A.M.Sub ι) :
    (T v).map (intMatrixCast ℚ (selImpl ℤ (fun i : ι => (i, v)))ᵀ) ≤ SubmoduleSystem.Sub.pi T := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  refine SubmoduleSystem.Sub.submoduleSystemIff.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    convert hx using 1
    funext i
    rw [arithmeticActionEqSum, Finset.sum_eq_single i]
    · simp [intMatrixCast, selImpl, Matrix.transpose_apply, Matrix.map_apply]
    · intro b _ hb
      simp [intMatrixCast, selImpl, Matrix.transpose_apply, Matrix.map_apply, Ne.symm hb]
    · simp
  · have h0 : (fun i => arithmeticAction A.M.W (intMatrixCast ℚ (selImpl ℤ (fun i : ι => (i, v)))ᵀ) x (i, j)) = 0 := by
      funext i
      rw [arithmeticActionEqSum]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [intMatrixCast, selImpl, Matrix.transpose_apply, Matrix.map_apply, hj]
    rw [h0]
    exact (T j).1.zero_mem

theorem submoduleSystemBound_17 (P : Matrix κ (ι × J) ℤ) (Q : Matrix ι κ ℤ) {c : ℤ} (hc : c ≠ 0) (v : J)
    (hQ : Q * P = c • selImpl ℤ (fun i : ι => (i, v))) (T T' : J → A.M.Sub ι)
    (hoff : ∀ w, w ≠ v → T' w = T w) :
    (SubmoduleSystem.Sub.pi T).map (intMatrixCast ℚ P) ⊓ (T' v).comap (intMatrixCast ℚ Q) ≤ (SubmoduleSystem.Sub.pi T').map (intMatrixCast ℚ P) := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  rw [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf] at hy
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy1
  refine SubmoduleSystem.Sub.specIffTop.2 ⟨x, ?_, rfl⟩
  have h2 := SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 hy2
  rw [← arithmeticActionIdentity, ← matrixIdentity_1314, hQ, matrixIdentity_475, matrixEqSel_3, actIdentity, arithmeticActionIdentity_7] at h2
  have hcqImpl : (c : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have h3 : x ∘ (fun i : ι => (i, v)) ∈ (T' v).1 := by
    have h4 := (T' v).1.smul_mem ((c : ℚ)⁻¹) h2
    rwa [smul_smul, inv_mul_cancel₀ hcqImpl, one_smul] at h4
  refine SubmoduleSystem.Sub.submoduleSystemIff.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    exact h3
  · rw [hoff j hj]
    exact SubmoduleSystem.Sub.submoduleSystemIff.1 hx j

theorem addIff_57 {R N : Type*} [Ring R] [AddCommGroup N] (inst : Module R N) {p q : Submodule R N}
    {x : N} : x ∈ p ⊔ q ↔ ∃ y ∈ p, ∃ z ∈ q, y + z = x :=
  Submodule.mem_sup

theorem subMemP {R N : Type*} [Ring R] [AddCommGroup N] (inst : Module R N) {p : Submodule R N} {x y : N}
    (hx : x ∈ p) (hy : y ∈ p) : x - y ∈ p :=
  p.sub_mem hx hy

theorem relBound_3 (T : ClosedSubmoduleSystem) {U U' V : T.Sub ι} (h : U ≤ U') : T.rel U V ≤ T.rel U' V := by
  have h1 := MeasuredSubmoduleSystem.relBound_7 _ U' V U
  rwa [inf_eq_right.2 h, inf_comm, T.rel_inf] at h1

theorem relBound (T : ClosedSubmoduleSystem) {U V V' : T.Sub ι} (h : V ≤ V') : T.rel U V' ≤ T.rel U V := by
  calc T.rel U V' ≤ T.rel U V + T.rel V V' := MeasuredSubmoduleSystem.relBound_2 _ _ _ _
    _ = T.rel U V := by rw [T.rel_eq_zero_of_le h, add_zero]

theorem submoduleSystemBound_12 (ℓ : Nat.Primes) (P : Matrix κ (ι × J) ℤ) (Q : Matrix ι κ ℤ) {c : ℤ} (hc : c ≠ 0)
    (v : J) (hQ : Q * P = c • selImpl ℤ (fun i : ι => (i, v))) (T T' : J → A.M.Sub ι)
    (hoff : ∀ w, w ≠ v → T' w = T w) (hle : T' v ≤ T v) :
    A.localImageDefectENNReal ℓ P (SubmoduleSystem.Sub.pi T) ≤ A.localImageDefectENNReal ℓ P (SubmoduleSystem.Sub.pi T') +
      ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (FiniteMassSubmoduleSystem.rank (T v) - FiniteMassSubmoduleSystem.rank (T' v))) := by
  classical
  have hTT : SubmoduleSystem.Sub.pi T' ≤ SubmoduleSystem.Sub.pi T := SubmoduleSystem.Sub.subBound_5 fun w => by
    by_cases hw : w = v
    · subst hw
      exact hle
    · rw [hoff w hw]
  set inrInl := (A.pl ℓ).T with isPreconnectedInProof_12
  set X := A.realize ℓ ((SubmoduleSystem.Sub.pi T).map (intMatrixCast ℚ P)) with hX
  set X' := A.realize ℓ ((SubmoduleSystem.Sub.pi T').map (intMatrixCast ℚ P)) with hX'
  set B1Impl := (A.realize ℓ (SubmoduleSystem.Sub.pi T)).map P with hB1
  set hLieEqLeSupLeft := (A.realize ℓ (SubmoduleSystem.Sub.pi T')).map P with hB1'
  set C := A.realize ℓ (T' v) with hC
  set artinLSeriesFilter := A.realize ℓ (T v) with hTvImpl
  set D := B1Impl.map Q ⊔ C with hD
  have hPadicValInt : B1Impl ≤ X := A.map_realize_le ℓ P _
  have hSubmoduleSystemIdentity_8 : hLieEqLeSupLeft ≤ B1Impl := SubmoduleSystem.Sub.monoIdentity P ((A.realize ℓ).monotone hTT)
  have h2 : inrInl.rel (B1Impl ⊔ X') B1Impl ≤ inrInl.rel X' hLieEqLeSupLeft := by
    have e1 : inrInl.rel (B1Impl ⊔ X') B1Impl = inrInl.rel X' B1Impl := by
      have h := inrInl.rel_map (1 : Matrix κ κ ℤ) X' B1Impl
      rw [SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.comapIffValuation_4] at h
      rw [sup_comm]
      exact h
    rw [e1]
    exact relBound inrInl hSubmoduleSystemIdentity_8
  have hkeyImpl : X ⊓ D.comap Q ≤ B1Impl ⊔ X' := by
    rw [SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    rw [SubmoduleSystem.Sub.subMatrixEq] at hx
    obtain ⟨hAddLeX, hxD⟩ := hx
    have hxDImpl := SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 hxD
    rw [hD, SubmoduleSystem.Sub.subMatrixEq_2] at hxDImpl
    obtain ⟨y, hy, z, hz, hyz⟩ := (addIff_57 _).1 hxDImpl
    obtain ⟨b, hb, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
    have hxb : x - b ∈ (X ⊓ C.comap Q).1 := by
      rw [SubmoduleSystem.Sub.subMatrixEq]
      refine ⟨subMemP _ hAddLeX (SubmoduleSystem.Sub.iffIffConst.1 hPadicValInt hb), ?_⟩
      refine SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.2 ?_
      rw [map_sub]
      convert hz using 1
      rw [← hyz]
      abel
    have hXC : X ⊓ C.comap Q ≤ X' := by
      rw [hX, hC, ← A.realize_inf_comap ℓ Q]
      exact (A.realize ℓ).monotone (submoduleSystemBound_17 P Q hc v hQ T T' hoff)
    rw [SubmoduleSystem.Sub.subMatrixEq_2]
    exact (addIff_57 _).2 ⟨b, hb, x - b, SubmoduleSystem.Sub.iffIffConst.1 hXC hxb, by abel⟩
  have hGrpOverIdentity_15 : C ≤ artinLSeriesFilter := (A.realize ℓ).monotone hle
  have hCoeffEqConstantCoeff : X.map Q ≤ artinLSeriesFilter := by
    refine (A.map_realize_le ℓ Q _).trans ?_
    rw [SubmoduleSystem.Sub.hIdentity, ← matrixIdentity_1314, hQ]
    exact (A.realize ℓ).monotone (submoduleSystemBound_21 c v T)
  have hByIdentity_374 : B1Impl.map Q ≤ artinLSeriesFilter := by
    rw [hB1, SubmoduleSystem.Sub.hIdentity, hQ]
    exact (A.map_realize_le ℓ _ _).trans ((A.realize ℓ).monotone (submoduleSystemBound_21 c v T))
  have hInrInlIdentity_4 : artinLSeriesFilter ∈ inrInl.C ι := (A.isPure_and_localRank_eq_rank ℓ (T v)).1.1
  have hIntegrableGtMul : C ∈ inrInl.C ι := (A.isPure_and_localRank_eq_rank ℓ (T' v)).1.1
  have hE : inrInl.scale (padicValInt ℓ c) artinLSeriesFilter ≤ B1Impl.map Q := by
    rw [← A.map_smul_eq_scale_padicValInt ℓ artinLSeriesFilter hInrInlIdentity_4 c hc]
    have hm : c • (1 : Matrix ι ι ℤ) = Q * (P * (selImpl ℤ (fun i : ι => (i, v)))ᵀ) := by
      rw [← Matrix.mul_assoc, hQ, Matrix.smul_mul, selEqOne_4]
    rw [hm, ← SubmoduleSystem.Sub.hIdentity, ← SubmoduleSystem.Sub.hIdentity]
    refine SubmoduleSystem.Sub.monoIdentity Q (SubmoduleSystem.Sub.monoIdentity P ?_)
    exact (A.map_realize_le ℓ _ _).trans ((A.realize ℓ).monotone (matrixLeSubmoduleSystem v T))
  have h3 : inrInl.rel X (B1Impl ⊔ X') ≤ ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (FiniteMassSubmoduleSystem.rank (T v) - FiniteMassSubmoduleSystem.rank (T' v))) := by
    calc inrInl.rel X (B1Impl ⊔ X') ≤ inrInl.rel X (X ⊓ D.comap Q) := relBound inrInl hkeyImpl
      _ = inrInl.rel X (D.comap Q) := inrInl.rel_inf X _
      _ = inrInl.rel (X.map Q ⊔ D) D := (inrInl.rel_map Q X D).symm
      _ ≤ inrInl.rel artinLSeriesFilter D := relBound_3 inrInl (sup_le hCoeffEqConstantCoeff (sup_le hByIdentity_374 hGrpOverIdentity_15))
      _ ≤ inrInl.rel artinLSeriesFilter (C ⊔ inrInl.scale (padicValInt ℓ c) artinLSeriesFilter) :=
          relBound inrInl (by rw [sup_comm, hD]; exact sup_le_sup_right hE C)
      _ ≤ (padicValInt ℓ c : ℝ≥0∞) * inrInl.rel artinLSeriesFilter (C ⊔ inrInl.scale 1 artinLSeriesFilter) := ArtinLSeries.NodeInterpolation.relBound_53 inrInl hIntegrableGtMul hInrInlIdentity_4 hGrpOverIdentity_15 _
      _ = (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (inrInl.localRank artinLSeriesFilter - inrInl.localRank C) := by
          rw [ArtinLSeries.NodeInterpolation.relEqENNReal_42 inrInl (A.isPure_and_localRank_eq_rank ℓ (T' v)).1 (A.isPure_and_localRank_eq_rank ℓ (T v)).1 hGrpOverIdentity_15]
      _ = ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (FiniteMassSubmoduleSystem.rank (T v) - FiniteMassSubmoduleSystem.rank (T' v))) := by
          rw [(A.isPure_and_localRank_eq_rank ℓ (T v)).2, (A.isPure_and_localRank_eq_rank ℓ (T' v)).2, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  show inrInl.rel X B1Impl ≤ inrInl.rel X' hLieEqLeSupLeft + _
  calc inrInl.rel X B1Impl ≤ inrInl.rel X (B1Impl ⊔ X') + inrInl.rel (B1Impl ⊔ X') B1Impl := MeasuredSubmoduleSystem.relBound_2 _ _ _ _
    _ ≤ ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (FiniteMassSubmoduleSystem.rank (T v) - FiniteMassSubmoduleSystem.rank (T' v))) + inrInl.rel X' hLieEqLeSupLeft :=
        add_le_add h3 h2
    _ = _ := add_comm _ _

end ArtinLSeries.NodeInterpolation.InfEqRightPadicValIntTheory
