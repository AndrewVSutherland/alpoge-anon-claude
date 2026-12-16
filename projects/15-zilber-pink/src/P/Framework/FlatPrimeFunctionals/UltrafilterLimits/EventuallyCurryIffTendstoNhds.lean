module

public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.ExistsMatrixDep
public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset BinaryIndex} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem injectiveGtInlLab (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × UniformDyadicSample I j => inlLab s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  have h1 := congrFun h (.inl false)
  have h2 := congrFun h (.inl true)
  simp [inlLab] at h1 h2
  rw [h1.1, h2.1, UniformDyadicSample.injectiveCMFieldProperties h1.2]

def cMFieldPropertiesInlLab (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : InjInjectiveCatData (MoveCarrier E) where
  U := ρ × κ × UniformDyadicSample I j
  X := MoveCarrier_2 ρ κ I j
  c u := s.v u.1 u.2.1
  l u := inlLab s I E j u.1 u.2.1 u.2.2
  inj := injectiveGtInlLab s I E j

theorem inlEqSSup (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) :
    (cMFieldPropertiesInlLab s I E j).val φ (.inl false) (inlInProof_12 s I E j (.inl false)) =
      φ.sSupInProof_2 (tendstoGtElimDistinct s I E j) (inlInProof_12 s I E j) := by
  unfold InjInjectiveCatData.val
  congr 1
  · funext z
    simp only [InjInjectiveCatData.evalEqSum, cMFieldPropertiesInlLab, tendstoGtElimDistinct]
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ =>
      (Fintype.sum_prod_type _).trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
        by dsimp only; congr 1))
  · funext v a
    rcases v with (_ | _) | e <;> simp [inlInProof_12]

def inlInProof_31 (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (v : Matrix ρ κ ℤ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') (I : Finset BinaryIndex) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (cMFieldPropertiesInlLab s' I E j).c u ≠ 0) : RealDepData ρ κ E :=
  ⟨φ, v, cMFieldPropertiesInlLab s' I E j, inlInProof_12 s' I E j (.inl false), h⟩

theorem sSupEqInl (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (cMFieldPropertiesInlLab s' I E j).c u ≠ 0) :
    φ.sSupInProof_2 (tendstoGtElimDistinct (s.directSum s') I E j) (inlInProof_12 (s.directSum s') I E j) =
      (inlInProof_31 φ s.v s' I j h).matrixDep_2 (cMFieldProperties_5 s.x I E j) fun i => s.β i - ioiLogUniv (s.x i) I j := by
  obtain ⟨dimInProof_29⟩ := UniformDyadicSample.nonempty_of_isPushforward hj
  rw [← inlEqSSup, RealDepData.matrixDep_2]
  refine (InjInjectiveCatData.injectiveInjEq φ (.inl false) (N := cMFieldPropertiesInlLab (s.directSum s') I E j)
    (N' := (inlInProof_31 φ s.v s' I j h).inlGt (cMFieldProperties_5 s.x I E j))
    (fun | .inl u => (.inl u.1, .inl u.2.1, u.2.2) | .inr u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    iterate 2 simp [cMFieldPropertiesInlLab, FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular]
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) <;> simp [cMFieldPropertiesInlLab, RealDepData.inlGt, inlInProof_31, FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular]
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) v
    · simp only [RealDepData.inlGt]
      rw [RealDepData.encodeBoundIffComapDistinct]
      rcases v with (_ | _) | a
      iterate 2
        change _ ↔ _ ∧ ω = ω'
        simp [cMFieldPropertiesInlLab, inlLab, comapDistinct, UniformDyadicSample.injectiveCMFieldProperties.eq_iff]
      · simp only [cMFieldPropertiesInlLab, inlLab, comapDistinct, subfieldInProof_21, cMFieldProperties_5, FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, Sum.elim_inl,
          Prod.mk.injEq, Sum.inl.injEq]
        refine and_congr_right fun h => ?_
        subst h
        exact Setoid.ker_def.symm
    all_goals rcases v with (_ | _) | a <;>
      simp [cMFieldPropertiesInlLab, RealDepData.inlGt, RealDepData.encodeBound, inlInProof_31, inlLab, FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular]
  · exact h.elim (fun ⟨r, i, hr⟩ => ⟨.inl (r, i, dimInProof_29), by simpa [RealDepData.inlGt, inlInProof_31] using hr⟩)
      fun ⟨u, hu⟩ => ⟨.inr u, hu⟩
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) <;>
      simp [RealDepData.inlGt, RealDepData.wt, RealDepData.encodeBound, comapDistinct, cMFieldPropertiesInlLab, inlLab, inlInProof_12, inlInProof_31, FilteredColumnSystem.directSum,
        FilteredColumnSystem.blockUpperTriangular]

theorem tendstoGtLam_7 (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (derivMemW p.2 * (p.2 + 1)) + K' / p.1)
      filterInProof_2 (𝓝 0) := by
  have h2 : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hw : Tendsto (fun j : ℕ => derivMemW j * (j + 1)) atTop (𝓝 0) := by
    have h := (((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)).const_mul 4).sqrt
    rw [mul_zero, Real.sqrt_zero] at h
    refine h.congr fun j => ?_
    rw [Function.comp_apply, derivMemW, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  have hL := ((tendsto_const_div_atTop_nhds_zero_nat K').comp tendsto_fst).mono_left
    (curry_le_prod (m := (hyperfilter ℕ : Filter ℕ)))
  have hj := Tendsto.curry (la := atTop) (lb := (hyperfilter ℕ : Filter ℕ)) (lc := 𝓝 0)
    (f := fun L j : ℕ => (L : ℝ) * (2 / 2 ^ j) + K * (derivMemW j * (j + 1))) (.of_forall fun L => by
      simpa using ((h2.const_mul (L : ℝ)).add (hw.const_mul K)).mono_left Nat.hyperfilter_le_atTop)
  rw [← add_zero (0 : ℝ)]
  exact hj.add hL

theorem valuePos_37 (j₀ : ℕ) : ∀ᶠ p in filterInProof_2, 0 < p.1 ∧ j₀ ≤ p.2 := by
  unfold filterInProof_2
  exact eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL =>
    ((eventually_ge_atTop j₀).filter_mono Nat.hyperfilter_le_atTop).mono fun j hj => ⟨hL, hj⟩)

end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
