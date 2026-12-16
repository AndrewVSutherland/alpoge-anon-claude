import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableHeightBounds.LogHeightFactorial

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl

namespace ProjectiveVarieties.E.CharZeroIsAlgClosedCondition_6

variable {s N n d a b : ℕ} {K : Type} [Field K] [NumberField K] {F : LieSubmoduleSubmoduleCondition_2 s N K}

theorem monoPowLePowLeft {c c' : ℕ} {H H' : ℝ} (l : c ≤ c') (l' : H ≤ H') : NumberFieldFinrankCondition_66 c H F → NumberFieldFinrankCondition_66 c' H' F :=
  fun ⟨L, i1Impl, i2Impl, i3Impl, g, h1, h2⟩ => ⟨L, i1Impl, i2Impl, i3Impl, g, h1.trans l, fun α => impInProof_5 l' (h2 α)⟩

omit [NumberField K] in
theorem existsMvPolynomialIdeal [CharZero K] (o : CramerGeneratesSolutionsGlobalData) (valuationLtIsAlgebraic : ValuationSubringCondition_7) (gi : IsHomogeneousCondition_2) (g : ArithmeticActionMvPolynomial n d a b F) (φ : K →+* ℂ) {T e' : ℕ} (y : Fin T → K) (h : CoeffMatrixCondition (existsNeZeroInjective y) (N - (n + 1)) e' F) :
    ∃ G : Fin (s + 1) → AddSubmonoidSubmoduleCarrier N ℂ, inrGt_2 G = map φ F ∧ (∀ j, (G j).totalDegree ≤ d) ∧ (∀ k, IsHomogeneousSubalgebraCondition n d a b k G) ∧ CoeffMatrixCondition (existsNeZeroInjective (φ ∘ y)) (N - (n + 1)) e' (inrGt_2 G) := by
  have g' := ((o.globalInProof s N n d a b K F).2 ℂ φ).2 g
  obtain ⟨G, hDLeG, hG⟩ := o.globalInProof_4 s N n d a b ℂ _ g'
  have hom : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
  refine ⟨G, hDLeG.symm, fun j => (hom j).totalDegree_le, (gi s N n d a b G hom).1 (hDLeG ▸ g'), ?_⟩
  have := (valuationLtIsAlgebraic s N _ d e' K ℂ φ F g.valueEqZero_17).1 _ h
  rwa [existsNeZeroInjective, Set.image_insert_eq, map_zero, ← Set.range_comp, hDLeG] at this

theorem powEqDet (o : CramerGeneratesSolutionsGlobalData) (e : SizedSizedTransferSearchData) (valuationLtIsAlgebraic : ValuationSubringCondition_7) : IsHomogeneousCondition_2 → CoeffFinrankCondition → FinrankCondition_2 → PrimrecNumberFieldCondition → ComputableCondition_4 InrGtCondition_2 → FinrankDiscrCondition_2 := by
  rintro gi ⟨c1, h1, H1⟩ ⟨cm, hm, MvPolynomialIsHomogeneousCondition⟩ ⟨E, pE, c3Impl, h3, H3Impl⟩ fd
  obtain ⟨c2, h2, H2⟩ := fd (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.searchInProof _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.searchInProof _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have isUnitComap : Computable fun σ => σ + c2 (σ + c1 σ + c1 σ) := ad i0 (h2.comp (ad (ad i0 h1) h1))
  have cW : Computable fun u => cm u * (1 + 1) + ((c3Impl u + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 :=
    ad (ad (mu hm (cs _)) (ad (ad (mu (ad h3 (cs 1)) (cs _)) (ad (ad ((e.searchInProof _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)
  refine ⟨_, cW.comp isUnitComap, fun σ s N n d a b K _ _ F sz a0 g b0Impl M M0 valuationLtOne => ?_⟩
  obtain ⟨H, H0, hH⟩ := factorialBound o.smoothHypersurfaces_3 F
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH valuationLtOne
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, hDLeG, instLogDetMax, ap, gc'⟩ := existsMvPolynomialIdeal o valuationLtIsAlgebraic gi g φ y gc
  obtain ⟨k, powEqMul_2, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (instLogDetMax j).trans (by omega)⟩
  obtain ⟨p, mulIdentity_5, τ', traceEqZero, mv⟩ := P ⟨a0, b0Impl⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, hComputable_24⟩ := ((e.transfer _ K ℂ φ (E k) k p y).2 τ').1 traceEqZero
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c2 (σ + c1 σ + c1 σ) := ⟨_, rfl⟩
  have ht := H3Impl u k p _ _ K y τ (by omega) mulIdentity_5 (Nat.mul_pos M0 d.factorial_pos) hComputable_24 fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have injectiveNeSubmatrix : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  simp only [← hu]
  exact monoPowLePowLeft (Nat.mul_le_mul_right _ (by omega)) ((e.searchInProof_2 (cm u) _ _ _ 1 _ 1 r1 injectiveNeSubmatrix).2.2.2.2.2.2.1 (one_mul _).ge).1
    (MvPolynomialIsHomogeneousCondition u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (injectiveNeSubmatrix.trans (e.searchInProof_2 _ 0 _ 0 0 _ 1 r1 injectiveNeSubmatrix).1) (hDLeG ▸ mv) fun i =>
      impInProof_5 ((Real.exp_le_exp.2 (ht i)).trans (up e.searchInProof_2 (c3Impl u) r1 M0 D1 (u := u) (by omega))) (o.smoothHypersurfaces_3 K _).1)

theorem idealLeOne (o : CramerGeneratesSolutionsGlobalData) (e : SizedSizedTransferSearchData) (valuationLtIsAlgebraic : ValuationSubringCondition_7) : ComputableMonotoneCondition_2 → IsHomogeneousCondition_2 → CoeffFinrankCondition → FinrankCondition_2 → ProjectiveVarietiesCondition_15 → ComputableNumberFieldCondition_10 → ComputableCondition_4 InrGtCondition_3 → ComputableFinrankCondition := by
  rintro finsuppAntidiagIffDegree gi ⟨c1, h1, H1⟩ ⟨cm, hm, MvPolynomialIsHomogeneousCondition⟩ tt ⟨E, pE, c3Impl, h3, H3Impl⟩ fd J hJImpl
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.searchInProof _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.searchInProof _ _).2 a b).2.1
  have finrankEqSubmodule : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ ^ g σ := fun a b => ((e.searchInProof _ _).2 a b).2.2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have isAdicCompleteIdeal_2 : Computable fun u => u * (3 * (u * (2 * u) ^ u)) := mu i0 (mu (cs 3) (mu i0 (finrankEqSubmodule (mu (cs 2) i0) i0)))
  obtain ⟨s2, hAddEqBy, e2⟩ : ∃ s2 : ℕ → ℕ, Computable s2 ∧ ∀ u, s2 u = u + u * (3 * (u * (2 * u) ^ u)) * J (cm u + u) * (2 * u) ^ cm u + u * (3 * (u * (2 * u) ^ u)) :=
    ⟨_, ad (ad i0 (mu (mu isAdicCompleteIdeal_2 (hJImpl.comp (ad hm i0))) (finrankEqSubmodule (mu (cs 2) i0) hm))) isAdicCompleteIdeal_2, fun _ => rfl⟩
  obtain ⟨c2, h2, H2⟩ := fd (fun s k => E (s2 (s + k))) ((pE.comp hAddEqBy).comp Primrec.nat_add.to_comp).to₂
  obtain ⟨W, cW, maxInProof_2, liftInProof⟩ := finsuppAntidiagIffDegree (fun u => cm u * (1 + 1) + ((c3Impl (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 + u)
    (ad (ad (ad (mu hm (cs _)) (ad (ad (mu (ad (ad (h3.comp hAddEqBy) (cs 1)) (cs 1)) (cs _)) (ad (ad ((e.searchInProof _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)) i0)
  have traceEqOne : Computable fun σ => σ + c1 σ + c1 σ := ad (ad i0 h1) h1
  refine ⟨fun σ => W (σ + c1 σ + c1 σ + c2 (σ + c1 σ + c1 σ)), cW.comp (ad traceEqOne (h2.comp traceEqOne)), fun σ s N n d a b K _ _ F sz a0 g b0Impl submoduleInProof_2 M H M0 H0 valuationLtOne hH => ?_⟩
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH valuationLtOne
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, hDLeG, instLogDetMax, ap, gc'⟩ := existsMvPolynomialIdeal o valuationLtIsAlgebraic gi g φ y gc
  obtain ⟨k, powEqMul_2, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (instLogDetMax j).trans (by omega)⟩
  obtain ⟨p, mulIdentity_5, τ', traceEqZero, mv⟩ := P ⟨a0, b0Impl⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, hComputable_24⟩ := (tt _ K ℂ φ _ k p y τ').1 traceEqZero
  have lc := (liftInProof _).trans (maxInProof_2 (Nat.add_le_add_left powEqMul_2 (σ + c1 σ + c1 σ)))
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c1 σ + c1 σ + k := ⟨_, rfl⟩
  beta_reduce at hComputable_24 lc ⊢
  rw [← hu] at hComputable_24 lc
  generalize W (σ + c1 σ + c1 σ + c2 (σ + c1 σ + c1 σ)) = c at lc ⊢
  have ht := H3Impl (s2 u) k _ p _ K y τ (by rw [e2]; omega) (Nat.mul_pos M0 d.factorial_pos) hComputable_24 fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have injectiveNeSubmatrix : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  refine ⟨cm u + u, by omega, by omega, fun H' hJInProof_3 hJ' => ?_⟩
  have powIdentity_6 : finrank ℚ K ≤ u := by omega
  have isUnitComap : c1 σ ≤ u := by omega
  have subIsSymm := fun i => heightLeFinrank o.smoothHypersurfaces_3 (hy i).1
  have U := up e.searchInProof_2 (c3Impl (s2 u) + 1) r1 M0 D1 (d := d) (u := u) (by omega)
  have B1Impl := injectiveNeSubmatrix.trans (e.searchInProof_2 ((c3Impl (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) 0 _ 0 0 _ 1 r1 injectiveNeSubmatrix).1
  have B2Impl := ((e.searchInProof_2 (cm u) ((c3Impl (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) _ _ 1 _ 1 r1 injectiveNeSubmatrix).2.2.2.2.2.2.1 (one_mul _).ge).1.trans
    ((e.searchInProof_2 _ c _ _ 0 _ _ r1 injectiveNeSubmatrix).2.2.1 (by omega) le_rfl le_rfl)
  refine monoPowLePowLeft (Nat.mul_le_mul_right _ (by omega)) ((pNeNatDegree r1 hJInProof_3).1.trans_le (mul_le_mul_of_nonneg_right B2Impl (by positivity)))
    (MvPolynomialIsHomogeneousCondition u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (one_le_mul_of_one_le_of_one_le B1Impl (pNeNatDegree (B := 1) r1 hJInProof_3).2) (hDLeG ▸ mv) fun i =>
      impInProof_5 (fin r1 powIdentity_6 isUnitComap H0 hJInProof_3 D1 hJ' subIsSymm U ((ht i).trans_eq (by rw [← e2]))) (o.smoothHypersurfaces_3 K _).1)

end ProjectiveVarieties.E.CharZeroIsAlgClosedCondition_6
