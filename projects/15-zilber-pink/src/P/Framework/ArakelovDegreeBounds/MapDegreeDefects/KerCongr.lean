module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace MatrixDegreeCalculus
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem oneIdentity_8 [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrixEqZero_27 : intMatrixCast ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem castIdentity_3 [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t :=
    Matrix.map_mul (f := Int.castRingHom ℚ)

theorem castIdentity_4 (s t : Matrix κ ι ℤ) : intMatrixCast ℚ (s - t) = intMatrixCast ℚ s - intMatrixCast ℚ t :=
    Matrix.map_sub _ Int.cast_sub s t

theorem matrixIdentity_148 (q : ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (q • t) = (q : ℚ) • intMatrixCast ℚ t := by
  ext
  simp [intMatrixCast]

theorem matrixIdentity_118 (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    intMatrixCast ℚ (fromCols t t') = fromCols (intMatrixCast ℚ t) (intMatrixCast ℚ t') := by ext i (j | j) <;> rfl

theorem matrixEqFromRows (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    intMatrixCast ℚ (fromRows t t') = fromRows (intMatrixCast ℚ t) (intMatrixCast ℚ t') := by ext (i | i) j <;> rfl

theorem matrixIdentity_140 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    intMatrixCast ℚ (fromBlocks t 0 0 t') = fromBlocks (intMatrixCast ℚ t) 0 0 (intMatrixCast ℚ t') := by
  ext (i | i) (j | j) <;> simp [intMatrixCast]

theorem injectiveMatrix_11 : Function.Injective (intMatrixCast ℚ : Matrix κ ι ℤ → _) :=
    Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem valuePos_34 (t : Matrix κ ι ℚ) : 0 < denMatrix t := Finset.prod_pos fun p _ => (t p.1 p.2).den_pos

theorem matrixEqDenMatrix (t : Matrix κ ι ℚ) : intMatrixCast ℚ (matrixInProof_195 t) = (denMatrix t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ denMatrix t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have e : (denMatrix t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [matrixInProof_195, intMatrixCast, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e, Rat.num_intCast]

theorem finitePlaceEqAlgebraMap (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ intMatrixCast ℚ u = (q : ℚ) • t :=
    ⟨denMatrix t, matrixInProof_195 t, by exact_mod_cast (valuePos_34 t).ne', by rw [matrixEqDenMatrix, Int.cast_natCast]⟩

theorem qNeMatrix (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ intMatrixCast ℚ u = (q : ℚ) • t ∧ intMatrixCast ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, hu⟩ := finitePlaceEqAlgebraMap t
  obtain ⟨q', u', hq', hu'⟩ := finitePlaceEqAlgebraMap t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩ <;>
    simp [matrixIdentity_148, hu, hu', smul_smul, mul_comm]

private theorem subIff_89 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {x : κ → M.W} :
    x ∈ (⊥ : M.Sub κ).1 ↔ x = 0 :=
  Submodule.mem_bot R

omit [Fintype κ] [Fintype κ'] in
private theorem elimIff_2 {W : Type} [Zero W] {a : κ → W} {b : κ' → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

private theorem subtypeEqInProof_8 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {t t' : Matrix κ ι R}
    (h : arithmeticAction M.W t = arithmeticAction M.W t') (X : M.Sub ι) : X.map t = X.map t' :=
  Subtype.ext (by rw [arithmeticActionIdentity_14, arithmeticActionIdentity_14, h])

section Ring
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem arithmeticActionIdentity_88 (h : X ≤ comap (t - t') ⊥) {x} (hx : x ∈ X.1) : arithmeticAction M.W t x = arithmeticAction M.W t' x := by
  exact sub_eq_zero.1 <| (arithmeticActionIdentity_8 t t' x).symm.trans <| subIff_89.1 ((show X.1 ≤ _ from h) hx)

theorem coeInjectiveImageCongrEq (h : X ≤ comap (t - t') ⊥) : X.map t = X.map t' := SubmoduleSystem.Sub.ext fun y => by
  simp only [specIffTop]
  exact exists_congr fun x => and_congr_right fun hx => by rw [arithmeticActionIdentity_88 h hx]

theorem ker_congr (h : X ≤ comap (t - t') ⊥) : X ⊓ comap t ⊥ = X ⊓ comap t' ⊥ := SubmoduleSystem.Sub.ext fun x => by
  simp only [subMatrixEq, Submodule.mem_inf, submoduleSystemIffArithmeticAction, subIff_89]
  exact and_congr_right fun hx => by rw [arithmeticActionIdentity_88 h hx]

theorem directSumSubmodulesEqComap_4 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.directSum X' ⊓ comap (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ comap t' (X.map t) := SubmoduleSystem.Sub.ext fun y => by
  simp only [specIffTop, subMatrixEq, Submodule.mem_inf, submoduleSystemIffArithmeticAction, directSumSubmodulesIffInl, subIff_89, arithmeticActionIdentity_6,
    arithmeticActionEqZero, arithmeticActionEqEval, zero_add]
  constructor
  · rintro ⟨z, ⟨⟨hl, hr⟩, h0⟩, rfl⟩
    exact ⟨hr, _, X.1.neg_mem hl, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h0⟩
  · rintro ⟨hy, x, hx, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem hx, hy⟩, ?_⟩, rfl⟩
    show arithmeticAction M.W t (-x) + arithmeticAction M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem directSumSubmodulesEqComap_3 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.directSum X' ⊓ comap (fromCols t t') ⊥ ⊓ comap (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ comap t ⊥).directSum ⊥ := SubmoduleSystem.Sub.ext fun z => by
  simp only [subMatrixEq, Submodule.mem_inf, submoduleSystemIffArithmeticAction, directSumSubmodulesIffInl, subIff_89, arithmeticActionIdentity_6, arithmeticActionEqZero,
    arithmeticActionEqEval, zero_add]
  constructor
  · rintro ⟨⟨⟨hl, -⟩, h0⟩, hr⟩
    exact ⟨⟨hl, by simpa [hr] using h0⟩, hr⟩
  · rintro ⟨⟨hl, h0⟩, hr⟩
    exact ⟨⟨⟨hl, by simp [hr]⟩, by simp [hr, h0]⟩, hr⟩

theorem directSumSubmodulesEqComap_2 (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.directSum X' ⊓ comap (fromBlocks t 0 0 t') ⊥ = (X ⊓ comap t ⊥).directSum (X' ⊓ comap t' ⊥) := SubmoduleSystem.Sub.ext fun z => by
  simp only [subMatrixEq, Submodule.mem_inf, submoduleSystemIffArithmeticAction, directSumSubmodulesIffInl, subIff_89, arithmeticActionEqElim_2, arithmeticActionEqZero,
    add_zero, zero_add, elimIff_2]
  exact and_and_and_comm
end Ring

variable {A : ArithmeticGaussianGeometry} {S : A.M.Sub ι}

theorem supportMonomialEqStep {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : intMatrixCast ℚ u = q • t)
    (S : A.M.Sub ι) : rationalImage u S = S.map t := by
  show S.map (intMatrixCast ℚ u) = _
  rw [h]
  refine le_antisymm (matrixLeS q t S) ?_
  simpa [smul_smul, inv_mul_cancel₀ hq] using matrixLeS q⁻¹ (q • t) S

theorem idealEqRingHom {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : intMatrixCast ℚ u = q • t)
    (S : A.M.Sub ι) : restrictedKernel u S = S ⊓ comap t ⊥ := by
  show S ⊓ comap (intMatrixCast ℚ u) ⊥ = _
  rw [h]
  congr 1
  exact SubmoduleSystem.Sub.ext fun x => by simp only [submoduleSystemIffArithmeticAction, subIff_89, actIdentity, smul_eq_zero, hq, false_or]

theorem evalDistinctIdentity (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : rationalImage (s * t) S = rationalImage s (rationalImage t S) := by
  show S.map (intMatrixCast ℚ (s * t)) = (S.map (intMatrixCast ℚ t)).map (intMatrixCast ℚ s)
  rw [SubmoduleSystem.Sub.hIdentity, castIdentity_3]

theorem evalDistinctIdentity_4 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    rationalImage t (restrictedKernel (s * t) S) = restrictedKernel s (rationalImage t S) := by
  show (S ⊓ comap (intMatrixCast ℚ (s * t)) ⊥).map (intMatrixCast ℚ t) = S.map (intMatrixCast ℚ t) ⊓ comap (intMatrixCast ℚ s) ⊥
  rw [castIdentity_3, ← comapEqV, comapSubmoduleIdentity_2]

theorem submoduleSystemIdentity_8 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : restrictedKernel t (restrictedKernel (s * t) S) = restrictedKernel t S := by
  have h : comap (intMatrixCast ℚ t) (⊥ : A.M.Sub κ) ≤ comap (intMatrixCast ℚ (s * t)) ⊥ := by
    rw [castIdentity_3, ← SubmoduleSystem.Sub.comapEqV]
    exact SubmoduleSystem.Sub.monotoneSetoid _ bot_le
  show S ⊓ comap (intMatrixCast ℚ (s * t)) ⊥ ⊓ comap (intMatrixCast ℚ t) ⊥ = S ⊓ comap (intMatrixCast ℚ t) ⊥
  rw [inf_assoc, inf_eq_right.2 h]

omit [Fintype κ] in
theorem arithmeticActionIdentity_15 (e : ι ≃ κ) (x : ι → A.M.W) : arithmeticAction A.M.W (reindexMatrix ℚ e) x = fun k => x (e.symm k) := by
  classical
  rw [show reindexMatrix ℚ e = selImpl ℚ e.symm from
      funext₂ fun _ _ => if_congr e.eq_symm_apply.symm rfl rfl, arithmeticActionIdentity_7]
  rfl

theorem iffSub {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (reindexSubspace e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  show x ∈ (S.map (reindexMatrix ℚ e)).1 ↔ _
  simp only [specIffTop, arithmeticActionIdentity_15]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨_, h, by simp⟩⟩

theorem arithmeticActionEqInl (x : ι ⊕ κ → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (projLeftMatrix ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [arithmeticActionEqSum, intMatrixCast, projLeftMatrix]

omit [Fintype ι] in
theorem arithmeticActionCastRingHom (x : κ → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  funext j
  cases j with
  | inl i => simp [arithmeticActionEqSum, intMatrixCast, inclRightMatrix]
  | inr j =>
    rw [arithmeticActionEqSum, Finset.sum_eq_single j (fun b _ hb => by
        have : (Sum.inr j : ι ⊕ κ) ≠ .inr b := fun h => hb (Sum.inr_injective h).symm
        simp [intMatrixCast, inclRightMatrix, this]) fun h => absurd (Finset.mem_univ _) h]
    simp [intMatrixCast, inclRightMatrix]

omit [Fintype ι] [Fintype κ] in
theorem elimEqX {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x :=
    Sum.elim_comp_inl_inr x

theorem matrixEqEvalDistinct (X : A.M.Sub (ι ⊕ κ)) : restrictedKernel (projLeftMatrix ι κ) X = directSumSubspace ⊥ (flat X) := SubmoduleSystem.Sub.ext fun x => by
  show x ∈ (X ⊓ comap (intMatrixCast ℚ (projLeftMatrix ι κ)) ⊥).1 ↔
    x ∈ ((⊥ : A.M.Sub ι).directSum (comap (intMatrixCast ℚ (inclRightMatrix ι κ)) X)).1
  simp only [subMatrixEq, Submodule.mem_inf, submoduleSystemIffArithmeticAction, directSumSubmodulesIffInl, subIff_89, arithmeticActionEqInl, arithmeticActionCastRingHom]
  rw [and_comm]
  exact and_congr_right fun h0 => by rw [← h0, elimEqX]

theorem evalDistinctEqBot (X : A.M.Sub κ) : rationalImage (inclRightMatrix ι κ) X = directSumSubspace ⊥ X := SubmoduleSystem.Sub.ext fun y => by
  show y ∈ (X.map (intMatrixCast ℚ (inclRightMatrix ι κ))).1 ↔ y ∈ ((⊥ : A.M.Sub ι).directSum X).1
  simp only [specIffTop, arithmeticActionCastRingHom, directSumSubmodulesIffInl, subIff_89]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩, fun ⟨h0, hx⟩ => ⟨_, hx, by rw [← h0, elimEqX]⟩⟩

theorem submatrixIdentity_11 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (reindexSubspace e S).map (t.submatrix f.symm e.symm) = reindexSubspace f (S.map t) := by
  show (S.map (reindexMatrix ℚ e)).map _ = (S.map t).map (reindexMatrix ℚ f)
  rw [SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.hIdentity]
  refine subtypeEqInProof_8 (LinearMap.ext fun x => ?_) S
  rw [arithmeticActionIdentity, arithmeticActionIdentity, arithmeticActionIdentity_15, arithmeticActionIdentity_15, arithmeticActionIdentity_18]
  funext k
  simp [Function.comp_def]

theorem comapSubmoduleIdentity_37 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    reindexSubspace e S ⊓ comap (t.submatrix f.symm e.symm) ⊥ = reindexSubspace e (S ⊓ comap t ⊥) := SubmoduleSystem.Sub.ext fun z => by
  simp only [subMatrixEq, Submodule.mem_inf, iffSub, submoduleSystemIffArithmeticAction, subIff_89, arithmeticActionIdentity_18, Equiv.symm_symm,
    Function.comp_def]
  exact and_congr_right fun _ =>
    ⟨fun h => funext fun k => by simpa using congrFun h (f k), fun h => funext fun k => by simp [h]⟩

theorem subMatrixEq_3 (e : ι ≃ κ) (S : A.M.Sub ι) : FiniteMassSubmoduleSystem.rank (reindexSubspace e S) = FiniteMassSubmoduleSystem.rank S := by
  have hk : S ⊓ comap (reindexMatrix ℚ e) ⊥ = ⊥ := SubmoduleSystem.Sub.ext fun x => by
    simp only [subMatrixEq, Submodule.mem_inf, submoduleSystemIffArithmeticAction, subIff_89, arithmeticActionIdentity_15]
    exact ⟨fun ⟨_, h⟩ => funext fun i => by simpa using congrFun h (e i),
      fun h => ⟨by simp [h], by rw [h]; rfl⟩⟩
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (reindexMatrix ℚ e) S, hk, FiniteMassSubmoduleSystem.rank_bot, add_zero]

variable (d : ArakelovDegree A)

private theorem degEqZero_4 {U : A.M.Sub Unit} (h : U ∈ A.stepSubspaces)
    (h' : Real.binEntropy (FiniteMassSubmoduleSystem.rank U) = 0) : d.deg U = 0 :=
  le_antisymm (d.nonpos U (submoduleSystemGen h)) (by simpa [h'] using d.step U h)

theorem degIdentity_8 (e : ι ≃ κ) (hS : A.IsStepGenerated S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [show T = reindexSubspace e S from SubmoduleSystem.Sub.ext fun x => by rw [h, iffSub]]
  exact d.reindex e S hS

theorem degEqZero_3 [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have all : ∀ {κ : Type} [Fintype κ] [IsEmpty κ] (T : A.M.Sub κ) (y : κ → A.M.W), y ∈ T.1 :=
    fun T y => Subsingleton.elim 0 y ▸ T.1.zero_mem
  have hS : S = ⊥ := SubmoduleSystem.Sub.ext fun x => iff_of_true (all _ _) (all _ _)
  have h := degIdentity_8 d (Equiv.sumEmpty ι ι) (submoduleSystemDirectSumSubmodules subInProof_21 subInProof_21) (T := S) fun x =>
    iff_of_true (all _ _) (all _ _)
  rw [d.directSum _ _ subInProof_21 subInProof_21, ← hS] at h
  linarith

theorem subEqDeg (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.IsStepGenerated (S j)) →
    d.deg (pi S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option
    (P := fun J [Fintype J] => ∀ S : J → A.M.Sub ι, (∀ j, A.IsStepGenerated (S j)) →
      d.deg (pi S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro α β _ e ih S hS
    let _ := Fintype.ofEquiv β e.symm
    rw [degIdentity_8 d ((Equiv.refl ι).prodCongr e) (submoduleSystemSub_3 fun a => hS (e a)) fun x => by
        simp only [submoduleSystemIff]
        exact ⟨fun h a => h (e a), fun h b => by simpa using h (e.symm b)⟩,
      ih _ fun a => hS (e a)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro S _
    simp [degEqZero_3]
  · intro α _ ih S hS
    let e : (ι × α) ⊕ ι ≃ ι × Option α :=
      ⟨Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none),
        fun p => p.2.elim (.inr p.1) fun a => .inl (p.1, a),
        by rintro (⟨_, _⟩ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    rw [degIdentity_8 d e (submoduleSystemDirectSumSubmodules (submoduleSystemSub_3 fun a => hS (some a)) (hS none)) fun x => by
        simp only [submoduleSystemIff, directSumSubmodulesIffInl, Option.forall]
        exact and_comm,
      d.directSum _ _ (submoduleSystemSub_3 fun a => hS (some a)) (hS none), ih _ fun a => hS (some a),
      Fintype.sum_option]
    ring

theorem degIdentity_3 {U : ι → A.M.Sub Unit} (h : ∀ j, A.IsStepGenerated (U j)) : d.deg (BinaryForms.piSubspace U) = ∑ j, d.deg (U j) := by
  rw [degIdentity_8 d (Equiv.punitProd ι) (submoduleSystemSub_3 h) fun x => by rw [BinaryForms.iffEquivIdentity, submoduleSystemIff]; rfl,
    subEqDeg d ι U h]

theorem degEqZero : d.deg (⊥ : A.M.Sub ι) = 0 := by
  rw [← BinaryForms.subEqBot_6 (J := ι), degIdentity_3 d fun _ => subInProof_21]
  exact Finset.sum_eq_zero fun _ _ =>
    degEqZero_4 d (subMembership_3 A) (by rw [FiniteMassSubmoduleSystem.rank_bot, Real.binEntropy_zero])

theorem degEqZero_2 : d.deg (⊤ : A.M.Sub ι) = 0 := by
  rw [← BinaryForms.subEqTop (J := ι), degIdentity_3 d fun _ => subInProof_24]
  refine Finset.sum_eq_zero fun _ _ => degEqZero_4 d (subMembership_2 A) ?_
  rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, Fintype.card_unit, Nat.cast_one, one_mul, Real.binEntropy_one]

end MatrixDegreeCalculus
end ArithmeticProofFramework
