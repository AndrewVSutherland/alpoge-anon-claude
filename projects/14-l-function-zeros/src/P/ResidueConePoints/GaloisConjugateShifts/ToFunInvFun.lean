module
public import P.ResidueConePoints.GaloisConjugateShifts.ContainsSpecialLinear
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.ResidueConePoints.GaloisConjugateShifts.IsUnitIdentity
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.ResidueConePoints.ProfileLinks.InsertUnionFoldr
public import P.ResidueConePoints.ProfileSpans.ValuePos

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.IsGaloisNatCastZmodValTheory.ProdUnivIffUnivProductUnivTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

theorem aevalIdentityIdentity_135 {R : Type} [CommRing R] {r : ℕ} (a b : R) (v : Fin (r + 1) → R) :
    ProjectiveLineCones.aevalIdentity_6 a (fun i => ProjectiveLineCones.aevalIdentity_6 b v i) = ProjectiveLineCones.aevalIdentity_6 (a + b) v := by
  show (ProjectiveLineCones.matrixInProof_53 r a).mulVec ((ProjectiveLineCones.matrixInProof_53 r b).mulVec v) = (ProjectiveLineCones.matrixInProof_53 r (a + b)).mulVec v
  rw [Matrix.mulVec_mulVec, ProjectiveLineCones.matrixIdentity_46]

theorem aevalIdentityEqZ {R : Type} [CommRing R] {r : ℕ} (v : Fin (r + 1) → R) : ProjectiveLineCones.aevalIdentity_6 0 v = v := by
  rw [ProjectiveLineCones.aevalIdentity_6, ProjectiveLineCones.matrixEqOne_7, Matrix.one_mulVec]

theorem mulVecEqSum {R : Type} [CommRing R] {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hM : ∀ i j, i < j → M i j = 0) (F c : Fin (r + 1) → R) (i : Fin (r + 1)) :
    M.mulVec (F + c) i = M i i * F i + ((∑ j, if j < i then M i j * F j else 0) + ∑ j, M i j * c j) := by
  have key : ∀ j, M i j * F j = (if j < i then M i j * F j else 0) + if i = j then M i j * F j else 0 := by
    intro j
    rcases lt_trichotomy j i with h | rfl | h
    · simp [h, h.ne']
    · simp
    · simp [hM i j h, not_lt.mpr h.le, h.ne]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  ring

def toFunInvFun_23 (r : ℕ) (ν Λ : Type) : (Fin (r + 1) × ν) × Λ ≃ (ν × Λ) × Fin (r + 1) where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun b := ((b.2, b.1.1), b.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def toFunInvFun_22 (r : ℕ) (ν Λ : Type) : (ν × Fin (r + 1)) × Λ ≃ (ν × Λ) × Fin (r + 1) where
  toFun y := ((y.1.1, y.2), y.1.2)
  invFun b := ((b.1.1, b.2), b.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem mulVecGt {R : Type} [CommRing R] [Fintype R] {r : ℕ} {σ σ' B : Type} [Fintype σ] [Fintype σ']
    [DecidableEq σ] [DecidableEq σ'] (e : σ ≃ B × Fin (r + 1)) (e' : σ' ≃ B × Fin (r + 1))
    (N : B → Matrix (Fin (r + 1)) (Fin (r + 1)) R) (hN : ∀ b, IsUnit (N b).det) {G : MixedSampleSpace → σ → R}
    (hG : IsUniformLocal G) :
    IsUniformLocal fun ω (y : σ') => (N (e' y).1).mulVec (fun i => G ω (e.symm ((e' y).1, i))) (e' y).2 := by
  let f : (σ → R) →+ (σ' → R) :=
    { toFun := fun g y => (N (e' y).1).mulVec (fun i => g (e.symm ((e' y).1, i))) (e' y).2
      map_zero' := by
        funext y
        change (N (e' y).1).mulVec (0 : Fin (r + 1) → R) (e' y).2 = 0
        rw [Matrix.mulVec_zero]
        rfl
      map_add' := fun g g' => by
        funext y
        change (N (e' y).1).mulVec ((fun i => g (e.symm ((e' y).1, i))) + fun i => g' (e.symm ((e' y).1, i)))
          (e' y).2 = _
        rw [Matrix.mulVec_add]
        rfl }
  have hf : Function.Surjective f := fun g => by
    refine ⟨fun x => ((N (e x).1)⁻¹.mulVec fun i => g (e'.symm ((e x).1, i))) (e x).2, ?_⟩
    funext y
    change (N (e' y).1).mulVec (fun i => ((N (e (e.symm ((e' y).1, i))).1)⁻¹.mulVec
      fun k => g (e'.symm ((e (e.symm ((e' y).1, i))).1, k))) (e (e.symm ((e' y).1, i))).2) (e' y).2 = g y
    simp only [Equiv.apply_symm_apply]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hN _), Matrix.one_mulVec]
    simp
  exact hG.comp (cardEqFintypeCardCardSubtype f hf)

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem isUnitIdentity_8 (S : PrimePowerFiltrationSystem D) {n r : ℕ} {a : ProjectiveLineCones.FinSignTypeAttributeData r} (ha : ProjectiveLineCones.MeasurableConditionCondition n a) (hf : ProjectiveLineCones.UnivFilterCondition_2 p a)
    (t : ZMod (p ^ n)) (ht : IsUnit t) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) :
    ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), (∀ i j, i < j → M i j = 0) ∧
      (∀ i, IsUnit (M i i)) ∧
      ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => ProjectiveLineCones.aevalIdentity_6 t (Z ω)) =
        ZeroFreeHalfPlane.Cone.lNeCard S n (a ∘ Fin.rev) fun ω => M.mulVec (Z ω) := by
  obtain ⟨T, hT0Impl, coefficientNormInProof, hT⟩ := isUnitIdentity_7 S ha hf (s := ((t.val : ℕ) : ℤ)) (s' := 0) (by simpa using ht) hZImpl
  refine ⟨T, hT0Impl, coefficientNormInProof, ?_⟩
  simp only [ProjectiveLineCones.coneAevalIdentity, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_zero, aevalIdentityEqZ] at hT
  exact hT

theorem coneEqSpan (S : PrimePowerFiltrationSystem D) {n r : ℕ} {σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B]
    (e : σ ≃ B × Fin (r + 1)) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ x, ZeroFreeHalfPlane.MeasurableCondition n (a x))
    {E : MixedSampleSpace → σ → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    ZeroFreeHalfPlane.Cone.lNeCard S n a E = boxSum Finset.univ fun b =>
      ZeroFreeHalfPlane.Cone.lNeCard S n (fun i => a (e.symm (b, i))) fun ω i => E ω (e.symm (b, i)) := by
  obtain ⟨ℒ, hfl, hmem, -, -⟩ := S.matrixEqZero_5 (n := n) (E := fun x ω => E ω x) hE
  unfold ZeroFreeHalfPlane.Cone.lNeCard
  rw [← Finset.map_univ_equiv e.symm, IndepIsDenseTheory.spanIdentity_7 hfl, ← Finset.univ_product_univ,
    ZeroFreeHalfPlane.Cone.FoldrConsFoldrTheory.spanIdentity_37 hfl]
  all_goals first
    | rfl
    | (intro q; exact hmem _ _ (ZeroFreeHalfPlane.Cone.coneSpanRange _ (ha _)))
    | (intro q _; exact hmem _ _ (ZeroFreeHalfPlane.Cone.coneSpanRange _ (ha _)))

end ArtinLSeries.GaloisConjugateShifts.IsGaloisNatCastZmodValTheory.ProdUnivIffUnivProductUnivTheory

namespace ArtinLSeries.GaloisConjugateShifts.IsGaloisNatCastZmodValTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ProdUnivIffUnivProductUnivTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem aevalIdentityIdentity_92 (w : PairMemDomUpperData L) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} {ν Θ : Type} [Fintype ν]
    [DecidableEq ν] [Fintype Θ] (A : ν → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ κ, ProjectiveLineCones.MeasurableConditionCondition n (A κ))
    (dirInProof_10 : ∀ κ, ProjectiveLineCones.UnivFilterCondition_2 (P : ℕ) (A κ)) (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (τ : L ≃ₐ[ℚ] L)
    (hs : ∀ τ', τ' ≠ τ → IsUnit (s τ - s τ'))
    (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (T : MixedSampleSpace → Θ)
    (ψ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n))
    (onePointZMod_41 : IsUniformLocal (pairVariables (fun o i => F i o) T)) :
    ∃ (u : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
      (φ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
        ZMod ((P : ℕ) ^ n)),
      (∀ i t (Y Y' : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
        (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') ∧
      resInProof_7 w P n A (fun _ => s τ)
          (fun y o => ProjectiveLineCones.aevalIdentity_6 (-s y.2) (fun i => F ((i, y.1.1), y.2) o + ψ ((i, y.1.1), y.2) (T o)) y.1.2) =
        w.derivationInProof.lNeCard P n (fun x => A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1))
          (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F x o + φ x (T o) fun j => F j o) := by
  classical
  haveI := (w.derivationInProof.core P).dense
  obtain ⟨G, hGdef⟩ : ∃ G : MixedSampleSpace → (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n),
      G = fun o j => F j o + ψ j (T o) := ⟨_, rfl⟩
  have hG : IsUniformLocal G := by
    obtain ⟨hF, -, overIndep_2⟩ := indepIff.mp onePointZMod_41
    have h := (Indep.mvPolynomialDvdAeval hF overIndep_2 fun t => Equiv.addRight fun j => ψ j t).1
    have e : (fun ω => (Equiv.addRight fun j => ψ j (T ω)) fun i => F i ω) = G := by
      funext ω j
      simp [hGdef]
    exact (congrArg IsUniformLocal e).mp h
  have hAddBound_18 : ∀ b : ν × (L ≃ₐ[ℚ] L), ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod ((P : ℕ) ^ n)),
      (∀ i j, i < j → M i j = 0) ∧ (∀ i, IsUnit (M i i)) ∧
      ZeroFreeHalfPlane.Cone.lNeCard (w.derivationInProof.sys P h7) n (A b.1) (fun ω => ProjectiveLineCones.aevalIdentity_6 (s τ - s b.2) fun i => G ω ((i, b.1), b.2)) =
        ZeroFreeHalfPlane.Cone.lNeCard (w.derivationInProof.sys P h7) n (fun i => A b.1 (if b.2 = τ then i else Fin.rev i))
          fun ω => M.mulVec fun i => G ω ((i, b.1), b.2) := by
    intro b
    have hZImpl : IsUniformLocal fun ω (i : Fin (r + 1)) => G ω ((i, b.1), b.2) := by
      let f : ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →+ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
        { toFun := fun g i => g ((i, b.1), b.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hf : Function.Surjective f := fun g => ⟨fun j => g j.1.1, rfl⟩
      exact hG.comp (cardEqFintypeCardCardSubtype f hf)
    by_cases hb : b.2 = τ
    · refine ⟨1, fun i j hij => Matrix.one_apply_ne hij.ne, fun i => by simp, ?_⟩
      simp only [hb, sub_self, ↓reduceIte, aevalIdentityEqZ, Matrix.one_mulVec]
    · obtain ⟨M, h0, h1, hM⟩ := isUnitIdentity_8 (w.derivationInProof.sys P h7) (hA b.1) (dirInProof_10 b.1) (s τ - s b.2) (hs b.2 hb) hZImpl
      refine ⟨M, h0, h1, ?_⟩
      simpa only [hb, ↓reduceIte, Function.comp_def] using hM
  choose M hM0Impl hM1 hENNRealIdentity using hAddBound_18
  have hDiagonalEqDet : ∀ b, IsUnit (M b).det := fun b => by
    rw [Matrix.det_of_isLowerTriangular _ fun ⦃i j⦄ hij => hM0Impl b i j hij]
    exact IsUnit.prod_univ_iff.mpr (hM1 b)
  have mulLeAdd : ∀ ω (x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)),
      (M (toFunInvFun_23 r ν _ x).1).mulVec (fun i => G ω ((toFunInvFun_23 r ν _).symm ((toFunInvFun_23 r ν _ x).1, i)))
          (toFunInvFun_23 r ν _ x).2 =
        ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x ω +
          ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) ω else 0) +
            ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T ω)) := by
    rintro ω ⟨⟨i, κ⟩, τ'⟩
    have hBaseMembership : (fun i' => G ω ((i', κ), τ')) = (fun i' => F ((i', κ), τ') ω) + fun i' => ψ ((i', κ), τ') (T ω) := by
      funext i'
      simp [hGdef]
    show (M (κ, τ')).mulVec (fun i' => G ω ((i', κ), τ')) i =
      ((hM1 (κ, τ') i).unit : ZMod ((P : ℕ) ^ n)) * F ((i, κ), τ') ω +
        ((∑ j, if j < i then M (κ, τ') i j * F ((j, κ), τ') ω else 0) + ∑ j, M (κ, τ') i j * ψ ((j, κ), τ') (T ω))
    rw [hBaseMembership, mulVecEqSum _ (hM0Impl _), IsUnit.unit_spec]
  have hV : IsUniformLocal fun o (y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      ProjectiveLineCones.aevalIdentity_6 (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2 :=
    mulVecGt (toFunInvFun_23 r ν _) (toFunInvFun_22 r ν _) (fun b => ProjectiveLineCones.matrixInProof_53 r (s τ - s b.2))
      (fun b => Matrix.isUnit_det_of_right_inverse (B := ProjectiveLineCones.matrixInProof_53 r (-(s τ - s b.2)))
        (by rw [ProjectiveLineCones.matrixIdentity_46, add_neg_cancel, ProjectiveLineCones.matrixEqOne_7])) hG
  have hW : IsUniformLocal fun o (x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)) =>
      ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x o +
        ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) o else 0) +
          ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T o)) :=
    (congrArg IsUniformLocal (funext fun o => funext fun x => mulLeAdd o x)).mp
      (mulVecGt (toFunInvFun_23 r ν _) (toFunInvFun_23 r ν _) M hDiagonalEqDet hG)
  have key : ZeroFreeHalfPlane.Cone.lNeCard (w.derivationInProof.sys P h7) n (fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2)
        (fun o y => ProjectiveLineCones.aevalIdentity_6 (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2) =
      ZeroFreeHalfPlane.Cone.lNeCard (w.derivationInProof.sys P h7) n
        (fun x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) => A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1))
        (fun o x => ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x o +
          ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) o else 0) +
            ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T o))) := by
    rw [coneEqSpan (a := fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2) _ (toFunInvFun_22 r ν _)
        (fun y => hA y.1.1 y.1.2) hV,
      coneEqSpan (a := fun x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) =>
        A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1)) _ (toFunInvFun_23 r ν _) (fun x => hA _ _) hW]
    congr 1
    funext ⟨κ, τ'⟩
    refine (hENNRealIdentity (κ, τ')).trans
      (congrArg (ZeroFreeHalfPlane.Cone.lNeCard (w.derivationInProof.sys P h7) n _) (funext fun ω => funext fun i => ?_))
    exact mulLeAdd ω ((i, κ), τ')
  refine ⟨fun x => (hM1 (x.1.2, x.2) x.1.1).unit, fun x t Y =>
    (∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * Y ((j, x.1.2), x.2) else 0) +
      ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) t, ?_, ?_⟩
  · intro x t Y Y' hY
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    split_ifs with hj
    · rw [hY ((j, x.1.2), x.2) hj]
    · rfl
  · have e1 : resInProof_7 w P n A (fun _ => s τ)
        (fun y o => ProjectiveLineCones.aevalIdentity_6 (-s y.2) (fun i => F ((i, y.1.1), y.2) o + ψ ((i, y.1.1), y.2) (T o)) y.1.2) =
        (w.derivationInProof.core P).evalEqZero_2 (ZeroFreeHalfPlane.Cone.lNeCard (w.derivationInProof.sys P h7) n
          (fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2)
          fun o y => ProjectiveLineCones.aevalIdentity_6 (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2) := by
      unfold resInProof_7
      rw [ZeroFreeHalfPlane.PairMemDomUpperData.coreIdentity w.derivationInProof P h7]
      congr 2
      funext o y
      rw [hGdef, sub_eq_add_neg, ← aevalIdentityIdentity_135]
    rw [e1, ZeroFreeHalfPlane.PairMemDomUpperData.coreIdentity w.derivationInProof P h7]
    exact congrArg _ key

end ArtinLSeries.GaloisConjugateShifts.IsGaloisNatCastZmodValTheory
