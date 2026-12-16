import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableEvenCondition
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ExistsDotProduct
import P.EffectiveAbelianVarieties.RiemannForms.ComputablePredComputable

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ChartsAndUniformization GaloisIsCommMonObjOfIsProperOfTheory ComputableAlgebraicNumbers CategoryTheory AlgebraicGeometry

variable {g k c : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem encardBound_12 (X : SubgroupRingAutMatrixActionData g k Γ) (c₀ : c ≠ 0) {S T : Set (ZmultiplesCarrier (Fin g) ⧸ X.lattice)}
    (h : ∀ y ∈ S, c • y ∈ T) : S.encard ≤ T.encard * ((c * k) ^ g * (c * k) ^ g : ℕ) := by
  have n₀ : (0 : ℤ) < (c * k : ℕ) := Nat.cast_pos.2 (mul_ne_zero c₀ X.ne_zero).bot_lt
  have submoduleInProof_89 : ∀ y : ZmultiplesCarrier (Fin g) ⧸ X.lattice, c • y = 0 → ∃ b : toLexInProof (Fin g) (c * k), y = (k • natDegreeEqEval b : ZmultiplesCarrier (Fin g)) := by
    intro y hy
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨l, hl⟩ := PadicAlgClRingAutTheory.isIntegralIff_2.1 (X.le ((QuotientAddGroup.eq_zero_iff (c • a)).1 hy))
    let r (z : ℤ) : Fin (c * k) := ⟨(z % (c * k : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ n₀.ne')).2
      (Int.emod_lt_of_pos _ n₀)⟩
    have hr : ∀ (x : ℚ) (z : ℤ), c • x = z →
        x - k • ((r z : ℕ) / (c * k : ℕ) : ℚ) = k • ((z / (c * k : ℕ) : ℤ) : ℚ) := fun x z e => by
      have e₁ : ((r z : ℕ) : ℚ) = z - (c * k : ℕ) * (z / (c * k : ℕ) : ℤ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ n₀.ne'), Int.emod_def]
        push_cast
        rfl
      have c₁ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c₀
      have k₁ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 X.ne_zero
      rw [e₁, ← e, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul (α := ℚ)]
      field_simp
      ring
    refine ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
    convert X.exponent _ (PadicAlgClRingAutTheory.isIntegralIff_2.2 ⟨(fun i => l.1 i / (c * k : ℕ), fun i => l.2 i / (c * k : ℕ)), rfl⟩) using 1
    exact Prod.ext (funext fun i => hr _ _ (congrFun (congrArg Prod.fst hl) i))
      (funext fun i => hr _ _ (congrFun (congrArg Prod.snd hl) i))
  let f (x : (ZmultiplesCarrier (Fin g) ⧸ X.lattice) × toLexInProof (Fin g) (c * k)) : ZmultiplesCarrier (Fin g) ⧸ X.lattice :=
    Function.invFun (c • ·) x.1 + (k • natDegreeEqEval x.2 : ZmultiplesCarrier (Fin g))
  refine (Set.encard_le_encard (t := f '' T ×ˢ Set.univ) fun y hy => ?_).trans ((Set.encard_image_le _ _).trans_eq ?_)
  · obtain ⟨b, hb⟩ := submoduleInProof_89 (y - Function.invFun (c • ·) (c • y)) (by
      rw [smul_sub, show c • Function.invFun (c • ·) (c • y) = c • y from Function.invFun_eq ⟨y, rfl⟩, sub_self])
    exact ⟨(c • y, b), ⟨h y hy, trivial⟩, (sub_eq_iff_eq_add'.1 hb).symm⟩
  · simp [Set.encard_prod]

private def sizeBound (c B : ℕ → ℕ) (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * x.1 * c (G + x.1), x.2 * (B (G + x.1) + (c (G + x.1) * x.1) ^ G * (c (G + x.1) * x.1) ^ G + 1))

private theorem actInProof_5 (c B : ℕ → ℕ) (G j : ℕ) (x : ℕ × ℕ) : x.2 ≤ ((sizeBound c B G)^[j] x).2 := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (ih (sizeBound c B G x))

private theorem computableGtSizeBound {c B : ℕ → ℕ} (hc : Computable c) (hB : Computable B) :
    Computable fun G => ((sizeBound c B G)^[G + 1] (1, 1)).2 :=
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := affineHeightIdeal.computableGt .snd
  have a : Computable fun x : ℕ × ℕ × ℕ => c (x.1 + x.2.1) := hc.comp (affineHeightIdeal.add .fst k)
  have b : Computable fun x : ℕ × ℕ × ℕ => B (x.1 + x.2.1) := hB.comp (affineHeightIdeal.add .fst k)
  have p : Computable fun x : ℕ × ℕ × ℕ => (c (x.1 + x.2.1) * x.2.1) ^ x.1 := affineHeightIdeal.pow (affineHeightIdeal.mul a k) .fst
  affineHeightIdeal.snd (affineHeightIdeal.iterate (h := sizeBound c B)
    ((affineHeightIdeal.mul (affineHeightIdeal.mul k k) a).pair (affineHeightIdeal.mul (affineHeightIdeal.snd .snd) (affineHeightIdeal.add (affineHeightIdeal.add b (affineHeightIdeal.mul p p)) (.const 1)))) .succ (.const _))

private theorem encardLeSizeBound (restrict : EncardCondition_2) {c B : ℕ → ℕ} (c₀ : ∀ t, c t ≠ 0)
    (h : ∀ t g k (X : SubgroupRingAutMatrixActionData g k ⊤), g + k ≤ t → X.isLocalRingIdentity.encard ≤ B t ∨
      ∃ p, X.LinearMatrixAdjointActionData p (c t) ∧ ∀ y ∈ X.isLocalRingIdentity, ∃ a, c t • y = (p a : ZmultiplesCarrier (Fin g)))
    (G j a : ℕ) (X : SubgroupRingAutMatrixActionData g k ⊤) (hG : g ≤ G) (hj : g < j) :
    a * X.isLocalRingIdentity.encard ≤ ((sizeBound c B G)^[j] (k, a)).2 := by
  induction j generalizing g k a with
  | zero => omega
  | succ j ih =>
    rcases h (G + k) g k X (by omega) with b | ⟨p, hp, inside⟩
    · refine (mul_le_mul_right b _).trans ?_
      rw [← Nat.cast_mul, Nat.cast_le]
      exact (Nat.mul_le_mul_left _ (le_add_right le_self_add)).trans (actInProof_5 c B G j (sizeBound c B G (k, a)))
    obtain ⟨g', lt, Y, hY⟩ := restrict g k _ _ X p (c₀ _) hp
    refine le_trans ?_ (ih (sizeBound c B G (k, a)).2 Y (by omega) (by omega))
    refine (mul_le_mul_right ((encardBound_12 X (c₀ (G + k)) (T := {y ∈ X.isLocalRingIdentity | ∃ a, y = (p a : ZmultiplesCarrier (Fin g))})
      fun y hy => ⟨fun σ => by rw [map_nsmul, hy σ], inside y hy⟩).trans (mul_le_mul_left hY _)) _).trans ?_
    rw [mul_comm Y.isLocalRingIdentity.encard, ← mul_assoc, ← Nat.cast_mul]
    refine mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (le_add_right (le_add_left ?_)))) _
    have := (mul_ne_zero (c₀ (G + k)) X.ne_zero).bot_lt
    gcongr

private theorem ringHomLeIsOfFinAddOrder {K : snocLast} (A : OverSpecGrpGaloisData K) : {P : Pt A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤
    {P : MatrixMvPolynomialMatrixZeroLocus A | IsOfFinAddOrder P ∧ ∀ s : DualCondition K, s • P = P}.encard := by
  refine Set.encard_le_encard_of_injOn (f := Pt.map A (algebraMap K AlgebraicNumbers) rfl)
    (fun P hP => ⟨AddMonoidHom.isOfFinAddOrder _ hP, fun s => Pt.ext ?_⟩) fun P _ Q _ e => Pt.ext ?_
  · change specMapImpl (s.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ specMapImpl (algebraMap K AlgebraicNumbers) ≫ P.xIdentity_2 = specMapImpl (algebraMap K AlgebraicNumbers) ≫ P.xIdentity_2
    rw [← Category.assoc, specMapImpl, specMapImpl, ← Spec.map_comp, ← CommRingCat.ofHom_comp, algebraicNumbersEqAlgebraMap]
  · have : Flat (specMapImpl (algebraMap K AlgebraicNumbers)) :=
      Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
    have : Surjective (specMapImpl (algebraMap K AlgebraicNumbers)) := ⟨Function.surjective_to_subsingleton _⟩
    have := Flat.epi_of_flat_of_surjective (specMapImpl (algebraMap K AlgebraicNumbers))
    exact (cancel_epi (specMapImpl (algebraMap K AlgebraicNumbers))).1 (congrArg Pt.xIdentity_2 e)

theorem existsComputable (start : ComputableNumberFieldCondition_6) (induced : IndexEncardCondition) (zero : PrimeIsAlgClosedCondition_2)
    (restrict : EncardCondition_2) {r B : ℕ → ℕ} (dense : ∀ t, r t ≠ 0 ∧ Even (r t) ∧
      ∀ g k (X : SubgroupRingAutMatrixActionData g k ⊤), g + k ≤ t → X.MvPolynomialTotalDegreeCondition_7 (r t) → X.isLocalRingIdentity.encard ≤ B t) :
    ∃ t : ℕ → ℕ → ℕ, (Computable r ∧ Computable B → Computable₂ t) ∧ ∀ g d, NumberFieldFinrankCondition_37 g d (t g d) := by
  obtain ⟨D, hD, start⟩ := start
  obtain ⟨H, hH, zero⟩ := zero
  obtain ⟨T, hT, bound⟩ : ∃ T : ℕ → ℕ, (Computable r ∧ Computable B → Computable T) ∧
      ∀ G g (X : SubgroupRingAutMatrixActionData g 1 ⊤), g ≤ G → X.isLocalRingIdentity.encard ≤ T G := by
    refine ⟨_, fun hc => computableGtSizeBound (c := fun t => (H (t + r t)).factorial)
      (affineHeightIdeal.instFactorialMax (hH.comp (affineHeightIdeal.add .id hc.1))) hc.2, fun G g X hg => ?_⟩
    refine le_trans (by simp) (encardLeSizeBound restrict (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => ?_)
      G (G + 1) 1 X hg (by omega))
    exact (em _).imp ((dense t).2.2 g k X ht) (zero g k _ _ _ X (by omega) (dense t).1 (dense t).2.1)
  refine ⟨fun g d => T (8 * g * D (g + d)), fun hc => (hT hc).comp
    (affineHeightIdeal.mul (affineHeightIdeal.mul (.const 8) .fst) (hD.comp (affineHeightIdeal.add .fst .snd))), fun g d K _ A hK hA => ?_⟩
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := start (g + d) K A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := induced _ Γ X i₀
  have k := hX.trans (hY.trans (bound (8 * g * D (g + d)) _ Y (by gcongr)))
  exact ⟨(ringHomLeIsOfFinAddOrder A).trans k, k⟩

theorem denseExistsComputable (start : ComputableNumberFieldCondition_6) (induced : IndexEncardCondition) (zero : PrimeIsAlgClosedCondition_2)
    (restrict : EncardCondition_2) (dense : ComputableEvenCondition) : ValuationComputableCondition := by
  refine ⟨fun ⟨e, C, h⟩ g d => ?_, fun ⟨e, C, he, hC, h⟩ => ?_⟩ <;> obtain ⟨r, B, hc, dense⟩ := dense e C h <;>
    obtain ⟨t, ht, k⟩ := existsComputable start induced zero restrict dense
  exacts [⟨_, k g d⟩, ⟨t, ht (hc he hC), k⟩]

end ExplicitAbelianVarieties
