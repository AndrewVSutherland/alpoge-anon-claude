module
public import P.ThetaNullHeights.SymmetricForms.LiftCondition
public import P.ThetaNullHeights.SymmetricForms.ArithmeticAbelianHeights
public import P.ThetaNullHeights.SymmetricForms.ColMatrixGt
public import P.ThetaNullHeights.SymmetricForms.HspanMatrix
public import P.ThetaNullHeights.SymmetricForms.CardEqT
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

open MvPolynomial Matrix Arithmetic.V.EffectiveForm

namespace LiftCondition_18

theorem hsmulHspan : FiniteDimensionalFinrankCondition_6 := by
  intro F V _ _ _ _ U m hm h0 hsmulImpl w hw
  classical
  obtain ⟨b, hbUImpl, hspanImpl, hli⟩ := exists_linearIndependent F U
  have hfin : b.Finite := hli.setFinite
  letI := hfin.fintype
  have hcard : Fintype.card b ≤ m := hli.fintype_card_le_finrank.trans hm
  have hw' : w ∈ Submodule.span F (Set.range ((↑) : b → V)) := by rw [Subtype.range_coe, hspanImpl]; exact hw
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (R := F)).mp hw'
  obtain ⟨ι⟩ : Nonempty (b ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  refine ⟨Function.extend ι (fun x => f x • (x : V)) 0, fun j => ?_, ?_⟩
  · by_cases h : ∃ x, ι x = j
    · obtain ⟨x, rfl⟩ := h
      rw [ι.injective.extend_apply]; exact hsmulImpl _ _ (hbUImpl x.2)
    · rw [Function.extend_apply' _ _ _ h]; exact h0
  · rw [← hf, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) fun j _ hj => ?_, Finset.sum_map]
    · exact Finset.sum_congr rfl fun x _ => ι.injective.extend_apply _ _ _
    · rw [Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hj (by simp [← hx])]; rfl

theorem matrixIdentity_1305 {R E : Type} [CommRing R] {k : ℕ} (f : E → E → R) (I₀ : Fin k → E) (c : E → Fin k → R)
    (hl : ∀ e e', f e e' = ∑ i, c e i * f (I₀ i) e') (hr : ∀ e e', f e e' = ∑ i, c e' i * f e (I₀ i))
    (I I' : Fin k → E) :
    (Matrix.of fun a b => f (I a) (I' b)).det = (Matrix.of fun a i => c (I a) i).det *
      (Matrix.of fun i i' => f (I₀ i) (I₀ i')).det * (Matrix.of fun b i => c (I' b) i).det := by
  have hM : (Matrix.of fun a b => f (I a) (I' b)) = (Matrix.of fun a i => c (I a) i) *
      (Matrix.of fun i i' => f (I₀ i) (I₀ i')) * (Matrix.of fun b i => c (I' b) i)ᵀ := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
    calc f (I a) (I' b) = ∑ i, c (I a) i * f (I₀ i) (I' b) := hl _ _
      _ = ∑ i, c (I a) i * ∑ i', c (I' b) i' * f (I₀ i) (I₀ i') :=
          Finset.sum_congr rfl fun i _ => by rw [← hr]
      _ = ∑ i', ∑ i, c (I a) i * f (I₀ i) (I₀ i') * c (I' b) i' := by
          simp only [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]

theorem boundedDegreeCard_12 {E τ κ : Type} [Fintype E] [DecidableEq E] [Fintype τ] [DecidableEq τ] {g : ℕ}
    (t₀ t₁ : τ) (ε : ArithmeticHyperbolicCarrier g τ → κ) (e e' : E) :
    Bounded (2 * Fintype.card τ + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2 + g ^ 2)
      (evalIdentity_2 t₀ t₁ ε e e') := by
  classical
  set σ := (κ × E) ⊕ (τ → E × E)
  have hw : ∀ j b t p, Bounded 2 (expBound t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ))
      j b e e' t p) := by
    intro j b t p
    have h1 : Bounded 2 (1 : MvPolynomial σ ℤ) := by
      simpa using (boundedDegree_2 σ σ 2 0 0 0).2.2.2.1 (1 : ℤ) (by norm_num)
    have hX : ∀ v, Bounded 2 (X v : MvPolynomial σ ℤ) := fun v =>
      (boundedDegree_2 σ σ 1 2 (X v) 0).1 (by norm_num) ((boundedDegree_2 σ σ 0 0 0 0).2.2.1 v)
    have ecInProof_2 : ∀ v v', Bounded 2 (X v * X v' : MvPolynomial σ ℤ) := fun v v' =>
      (boundedDegree_2 σ σ 1 1 (X v) (X v')).2.2.2.2.2.2.1 ((boundedDegree_2 σ σ 0 0 0 0).2.2.1 v)
        ((boundedDegree_2 σ σ 0 0 0 0).2.2.1 v')
    unfold expBound
    split_ifs
    all_goals first | exact h1 | exact (boundedDegree_2 σ σ 2 0 0 0).2.1 | exact hX _ | exact ecInProof_2 _ _
  unfold evalIdentity_2
  have hq : ∀ j b q, Bounded (Fintype.card τ * 2 + 1)
      ((∏ t, expBound t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t)) *
        X (Sum.inr q)) := by
    intro j b q
    have hp := ((boundedDegree_2 σ τ 2 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun t => expBound t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t))
      fun t _ => hw j b t (q t)).2
    rw [Finset.card_univ] at hp
    exact (boundedDegree_2 σ σ _ 1 _ _).2.2.2.2.2.2.1 hp ((boundedDegree_2 σ σ 0 0 0 0).2.2.1 _)
  have hsq : ∀ j b, Bounded (Fintype.card τ * 2 + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ)
      (∑ q : τ → E × E, (∏ t, expBound t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t
        (q t)) * X (Sum.inr q)) := by
    intro j b
    have := ((boundedDegree_2 σ (τ → E × E) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
      fun q _ => hq j b q).1
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod] at this; exact this
  have hUnivEqCardLeUniv : (univInProof_19 t₀ t₁).card ≤ 2 := (Finset.card_le_univ _).trans (by simp)
  have hsbImpl : ∀ j, Bounded (Fintype.card τ * 2 + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2)
      (∑ b ∈ univInProof_19 t₀ t₁, ∑ q : τ → E × E, (∏ t, expBound t₀ t₁
        (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t)) * X (Sum.inr q)) := by
    intro j
    have := ((boundedDegree_2 σ Bool _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (univInProof_19 t₀ t₁) _ fun b _ => hsq j b).1
    exact (boundedDegree_2 σ σ _ _ _ 0).1 (by omega) this
  have := ((boundedDegree_2 σ (Fin (g ^ 2)) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ fun j _ => hsbImpl j).1
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact (boundedDegree_2 σ σ _ _ _ 0).1 (by omega) this

theorem evalNeZero {F E τ : Type} [Field F] [CharZero F] [Fintype E] [DecidableEq E] [Fintype τ]
    [DecidableEq τ] {g k : ℕ} (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (t₀ t₁ : τ)
    (ht₁ : (∃ t, t ≠ t₀) → t₁ ≠ t₀) (hInv : CharZeroMatrixCondition_3) (hsym : ∀ t, (B t).IsSymm)
    (finiteIndexInProof_59 : ∀ t (u w : Fin g → F), u ⬝ᵥ B t *ᵥ w = w ⬝ᵥ B t *ᵥ u) (hli : LinearIndependent F B)
    (hH : Submodule.span F (Set.range H) = ⊤) (col : Fin k → τ × E) (I₀ : Fin k → E) (c : E → Fin k → F)
    (periodPair : ∀ e t, H e ᵥ* B t = ∑ i, c e i • (H (I₀ i) ᵥ* B t)) (A₀ : Matrix (Fin k) (Fin k) F)
    (hA : ∀ i j, A₀ i j = H (I₀ i) ⬝ᵥ B (col j).1 *ᵥ H (col j).2) (hDetNeZero_2 : A₀.det ≠ 0) (hKLeG : k ≤ g)
    (hk : 0 < k) :
    ∃ p : ArithmeticHyperbolicCarrier g τ × Fin g → F, eval p (Matrix.of fun i i' => natDegreeIdentity H B t₀ t₁ (I₀ i) (I₀ i')).det ≠ 0 := by
  classical
  set BbImpl : τ → Matrix (Fin k) (Fin k) F := fun t => Matrix.of fun i i' => H (I₀ i) ⬝ᵥ B t *ᵥ H (I₀ i') with hBBound_6
  have hIsSymmEqBy : ∀ t, (BbImpl t).IsSymm := fun t => by
    show (BbImpl t)ᵀ = BbImpl t
    exact Matrix.ext fun i i' => by simp [hBBound_6, finiteIndexInProof_59 t (H (I₀ i'))]
  have hkerImpl : ∀ x : Fin k → F, (∀ t, BbImpl t *ᵥ x = 0) → x = 0 := by
    intro x hx
    set y : Fin g → F := ∑ i', x i' • H (I₀ i') with hy
    have hy1 : ∀ t i, H (I₀ i) ⬝ᵥ B t *ᵥ y = 0 := by
      intro t i
      have := congrFun (hx t) i
      simp only [hBBound_6, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      simp only [hy, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      rw [← this]; exact Finset.sum_congr rfl fun i' _ => by simp only [dotProduct, mulVec]; ring
    have hy2 : ∀ t, B t *ᵥ y = 0 := fun t => vEqZero_22 H hH _ fun e => by
      rw [dotProduct_comm, dotProduct_mulVec, periodPair, sum_dotProduct]
      simp only [smul_dotProduct, ← dotProduct_mulVec, hy1, smul_eq_mul, mul_zero, Finset.sum_const_zero]
    apply Matrix.eq_zero_of_vecMul_eq_zero hDetNeZero_2
    funext j
    have h0 : y ⬝ᵥ B (col j).1 *ᵥ H (col j).2 = 0 := by rw [finiteIndexInProof_59, hy2, dotProduct_zero]
    rw [Pi.zero_apply, ← h0, hy, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    show ∑ i, x i * A₀ i j = ∑ i, x i * (H (I₀ i) ⬝ᵥ B (col j).1 *ᵥ H (col j).2)
    simp only [hA]
  have hSpanIdentity_4 : Submodule.span F (Set.range fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) =
      ⊤ := by
    by_contra hNeInProof
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hNeInProof)
    apply hφ
    have hδ : ∀ t, φ (fun j => if t = j then 1 else 0) = 0 := by
      have hCombIdentity : ∑ t, φ (fun j => if t = j then 1 else 0) • B t = 0 := by
        refine Matrix.ext fun a b => ?_
        have hm := hle (Submodule.subset_span ⟨(Pi.single a 1, Pi.single b 1), rfl⟩)
        rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at hm
        simpa [Matrix.sum_apply, mul_comm] using hm
      intro t
      exact linearIndependent_iff'.mp hli Finset.univ _ hCombIdentity t (Finset.mem_univ t)
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]; simp [hδ]
  set matrixInProof_1007 : (τ → (Fin g → F) × (Fin g → F)) → Matrix (Fin k) (Fin k) F := fun X => Matrix.of fun i i' =>
    (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det
    with hPowEqDrop
  set hAlgOfSizeEqImp : (τ → (Fin g → F) × (Fin g → F)) → Matrix (Fin k) (Fin k) F := fun X => Matrix.of fun i i' =>
    (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (X t).2 else if t = t₁ then H (I₀ i') ⬝ᵥ B s *ᵥ (X t).2
      else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det with indepInProof_49
  let pt : (Fin (g ^ 2) → τ → (Fin g → F) × (Fin g → F)) → (Fin (g ^ 2) → τ → (Fin g → F) × (Fin g → F)) →
      ArithmeticHyperbolicCarrier g τ × Fin g → F := fun XaImpl Xb v =>
    (if v.1.2.2.2 then (if v.1.2.1 then Xb v.1.1 v.1.2.2.1 else XaImpl v.1.1 v.1.2.2.1).2
      else (if v.1.2.1 then Xb v.1.1 v.1.2.2.1 else XaImpl v.1.1 v.1.2.2.1).1) v.2
  have hα : ∀ XaImpl Xb j i i', eval (pt XaImpl Xb) (Matrix.of fun s t => polyInProof H B t₀ t₁ j false (I₀ i) (I₀ i') t s).det =
      matrixInProof_1007 (XaImpl j) i i' := by
    intro XaImpl Xb j i i'
    rw [RingHom.map_det]; simp only [hPowEqDrop, Matrix.of_apply]; congr 1
    exact Matrix.ext fun s t => by simp [evalIdentity_220, pt]
  have hβ : ∀ XaImpl Xb j i i', eval (pt XaImpl Xb) (Matrix.of fun s t => polyInProof H B t₀ t₁ j true (I₀ i) (I₀ i') t s).det =
      hAlgOfSizeEqImp (Xb j) i i' := by
    intro XaImpl Xb j i i'
    rw [RingHom.map_det]; simp only [indepInProof_49, Matrix.of_apply]; congr 1
    exact Matrix.ext fun s t => by simp [evalIdentity_220, pt]
  have hmapImpl : ∀ XaImpl Xb, (eval (pt XaImpl Xb)).mapMatrix (Matrix.of fun i i' => natDegreeIdentity H B t₀ t₁ (I₀ i) (I₀ i')) =
      ∑ j, (matrixInProof_1007 (XaImpl j) + if t₁ = t₀ then 0 else hAlgOfSizeEqImp (Xb j)) := fun XaImpl Xb => Matrix.ext fun i i' => by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.sum_apply]
    unfold natDegreeIdentity; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    by_cases h : t₁ = t₀
    · rw [show univInProof_19 t₀ t₁ = {false} from if_pos h, Finset.sum_singleton, hα]
      simp [h]
    · rw [show univInProof_19 t₀ t₁ = Finset.univ from if_neg h, Fintype.sum_bool, hα, hβ]
      rw [if_neg h, Matrix.add_apply, add_comm]
  obtain ⟨hExistsLeftInv, hmem, hdetImpl⟩ := hInv F τ k BbImpl hIsSymmEqBy hkerImpl
  by_cases hNeInProof : t₁ = t₀
  · have hallImpl : ∀ t, t = t₀ := fun t => by_contra fun h => (ht₁ ⟨t, h⟩) hNeInProof
    letI : Unique τ := ⟨⟨t₀⟩, hallImpl⟩
    have hMatrixIdentity_207 : ∀ X, matrixInProof_1007 X = BbImpl t₀ := fun X => Matrix.ext fun i i' => by
      simp [hPowEqDrop, hBBound_6, Matrix.det_unique, hallImpl default]
    have hSpanIdentity_9 : hExistsLeftInv ∈ Submodule.span F {BbImpl t₀} := by
      refine (Submodule.span_le.mpr ?_) hmem
      rintro M (⟨t, rfl⟩ | ⟨t, t', C, rfl⟩)
      · rw [hallImpl t]; exact Submodule.subset_span rfl
      · rw [hallImpl t, hallImpl t', sub_self]; exact Submodule.zero_mem _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hSpanIdentity_9
    have hb : (BbImpl t₀).det ≠ 0 := by intro h0; apply hdetImpl; rw [← ha, Matrix.det_smul, h0, mul_zero]
    refine ⟨pt (fun _ _ => 0) (fun _ _ => 0), ?_⟩
    have hm := hmapImpl (fun _ _ => 0) (fun _ _ => 0)
    rw [RingHom.map_det]
    erw [hm]
    simp only [hNeInProof, if_true, add_zero, hMatrixIdentity_207, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul F, Matrix.det_smul]
    have hg : (g : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (pow_ne_zero _ (by simpa using pow_ne_zero 2 hg)) hb
  · have hMaxIdentity_4 : matrixInProof_1007 (fun _ => 0) = 0 := Matrix.ext fun i i' => by
      simp only [hPowEqDrop, Matrix.of_apply, Matrix.zero_apply]
      exact Matrix.det_eq_zero_of_column_eq_zero t₁ fun s => by simp [hNeInProof]
    have hLatticeEqHL : hAlgOfSizeEqImp (fun _ => 0) = 0 := Matrix.ext fun i i' => by
      simp only [indepInProof_49, Matrix.of_apply, Matrix.zero_apply]
      exact Matrix.det_eq_zero_of_column_eq_zero t₀ fun s => by simp
    set U : Set (Matrix (Fin k) (Fin k) F) := {M | ∃ X Y, M = matrixInProof_1007 X + hAlgOfSizeEqImp Y} with hU
    have hle : Submodule.span F (Set.range BbImpl ∪ {N | ∃ t t' C, N = BbImpl t * C * BbImpl t' - BbImpl t' * C * BbImpl t}) ≤
        Submodule.span F U := by
      rw [Submodule.span_le]
      rintro M (⟨t, rfl⟩ | ⟨t, t', C, rfl⟩)
      · refine Submodule.span_mono ?_ (hspanMatrix_2 F τ g k B (fun i => H (I₀ i)) t₀ hSpanIdentity_4 t)
        rintro _ ⟨X, rfl⟩; exact ⟨X, fun _ => 0, by rw [hLatticeEqHL, add_zero]⟩
      · refine Submodule.span_mono ?_
          (hsymmHspan F τ g k B (fun i => H (I₀ i)) t₀ t₁ (Ne.symm hNeInProof) hsym hSpanIdentity_4 t t' C)
        rintro _ ⟨Y, rfl⟩; exact ⟨fun _ => 0, Y, by rw [hMaxIdentity_4, zero_add]⟩
    have hdim : Module.finrank F (Matrix (Fin k) (Fin k) F) ≤ g ^ 2 := by
      have := Nat.mul_le_mul hKLeG hKLeG
      simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]; nlinarith [this]
    have hsmImpl : ∀ (a : F) M, M ∈ U → a • M ∈ U := by
      rintro a _ ⟨X, Y, rfl⟩
      refine ⟨Function.update X t₁ (a • (X t₁).1, (X t₁).2), Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2), ?_⟩
      rw [smul_add]
      congr 1
      · refine Matrix.ext fun i i' => ?_
        simp only [hPowEqDrop, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have := detIdentity_35 t₁ (fun _ : Unit => a)
          (fun _ => Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else (X t).1 ⬝ᵥ B s *ᵥ (X t).2)
          (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else
            (Function.update X t₁ (a • (X t₁).1, (X t₁).2) t).1 ⬝ᵥ B s *ᵥ
              (Function.update X t₁ (a • (X t₁).1, (X t₁).2) t).2)
          (fun _ s t ht => by simp [Function.update_of_ne ht]) (fun s => by simp [hNeInProof, smul_dotProduct])
        simpa using this.symm
      · refine Matrix.ext fun i i' => ?_
        simp only [indepInProof_49, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have := detIdentity_35 t₁ (fun _ : Unit => a)
          (fun _ => Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (Y t).2 else if t = t₁ then
            H (I₀ i') ⬝ᵥ B s *ᵥ (Y t).2 else (Y t).1 ⬝ᵥ B s *ᵥ (Y t).2)
          (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2
            else if t = t₁ then H (I₀ i') ⬝ᵥ B s *ᵥ (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2
            else (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).1 ⬝ᵥ B s *ᵥ
              (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2)
          (fun _ s t ht => by simp [Function.update_of_ne ht, ht])
          (fun s => by simp [hNeInProof, mulVec_smul, dotProduct_smul])
        simpa using this.symm
    have hMetricIdentity_5 : (0 : Matrix (Fin k) (Fin k) F) ∈ U := ⟨fun _ => 0, fun _ => 0, by rw [hMaxIdentity_4, hLatticeEqHL, add_zero]⟩
    obtain ⟨u, hu, hsum⟩ := hsmulHspan F _ U (g ^ 2) hdim hMetricIdentity_5 hsmImpl hExistsLeftInv (hle hmem)
    have hu' : ∀ j, ∃ X Y, u j = matrixInProof_1007 X + hAlgOfSizeEqImp Y := fun j => hu j
    choose XaImpl Xb huInProof_4 using hu'
    refine ⟨pt XaImpl Xb, ?_⟩
    have hm := hmapImpl XaImpl Xb
    rw [RingHom.map_det]
    erw [hm]
    simp only [hNeInProof, if_false]
    have hs : ∑ j, (matrixInProof_1007 (XaImpl j) + hAlgOfSizeEqImp (Xb j)) = hExistsLeftInv := by
      rw [← hsum]; exact Finset.sum_congr rfl fun j _ => (huInProof_4 j).symm
    rw [hs]; exact hdetImpl

end LiftCondition_18

open LiftCondition_18 in
public theorem liftCondition_118 : LiftCondition_18 := by
  intro hInv G G' hG s g k E τ F _ _ _ _ _ _ H B col hs hsym hli hH N hrank
  classical
  obtain ⟨t₀⟩ := ‹Nonempty τ›
  have hN : ∀ e q, N e q = H e ⬝ᵥ B q.1 *ᵥ H q.2 := fun _ _ => rfl
  have finiteIndexInProof_59 : ∀ t (u w : Fin g → F), u ⬝ᵥ B t *ᵥ w = w ⬝ᵥ B t *ᵥ u := fun t u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hsym t).eq, dotProduct_comm]
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso; subst h0
      have hz : ∀ e q, N e q = 0 := fun e q => by
        have := congrFun (hrank.2 ![q]) ![e]
        simpa [matrixGt, Matrix.det_fin_one] using this
      apply hli.ne_zero t₀
      have hvImpl : ∀ e', B t₀ *ᵥ H e' = 0 := fun e' => vEqZero_22 H hH _ fun e => by
        rw [dotProduct_comm]; exact hz e (t₀, e')
      have mulLeAdd : ∀ a, B t₀ a = 0 := fun a => vEqZero_22 H hH _ fun e' => by
        have := congrFun (hvImpl e') a; simpa [mulVec] using this
      exact Matrix.ext fun a b => by simpa using congrFun (mulLeAdd a) b
    · exact h0
  have hng : Fintype.card τ ≤ g ^ 2 := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_matrix, Module.finrank_self, sq] using this
  obtain ⟨I₀, hA, c, hc⟩ := colMatrixGt E (τ × E) F k N col hrank
  set A₀ : Matrix (Fin k) (Fin k) F := Matrix.of fun i j => N (I₀ i) (col j) with hA₀
  have hDetNeZero_2 : A₀.det ≠ 0 := hA
  have hKLeG : k ≤ g := by
    have hmul : A₀ = (Matrix.of fun i a => H (I₀ i) a) *
        (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F) := by
      refine Matrix.ext fun i j => ?_; simp [hA₀, hN, Matrix.mul_apply, dotProduct]
    have h1 := Matrix.rank_of_isUnit A₀ ((Matrix.isUnit_iff_isUnit_det A₀).mpr (isUnit_iff_ne_zero.mpr hDetNeZero_2))
    have h2 := Matrix.rank_mul_le_right (Matrix.of fun i a => H (I₀ i) a)
      (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F)
    have h3 := Matrix.rank_le_card_height
      (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F)
    rw [← hmul, h1] at h2; simp at h2 h3; omega
  have periodPair : ∀ e t, H e ᵥ* B t = ∑ i, c e i • (H (I₀ i) ᵥ* B t) := fun e t => by
    have := vEqZero_22 H hH (H e ᵥ* B t - ∑ i, c e i • (H (I₀ i) ᵥ* B t)) fun a => by
      rw [sub_dotProduct, sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec]
      rw [sub_eq_zero]; exact hc e (t, a)
    exact sub_eq_zero.mp this
  have hleft : ∀ e t a, H e ⬝ᵥ B t *ᵥ H a = ∑ i, c e i * (H (I₀ i) ⬝ᵥ B t *ᵥ H a) := fun e t a => hc e (t, a)
  have hright : ∀ e t a, H a ⬝ᵥ B t *ᵥ H e = ∑ i, c e i * (H a ⬝ᵥ B t *ᵥ H (I₀ i)) := fun e t a => by
    rw [finiteIndexInProof_59 t (H a), hleft]; exact Finset.sum_congr rfl fun i _ => by rw [finiteIndexInProof_59 t (H (I₀ i))]
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : τ, (∃ t, t ≠ t₀) → t₁ ≠ t₀ := by
    by_cases h : ∃ t, t ≠ t₀
    · obtain ⟨t, ht⟩ := h; exact ⟨t, fun _ => ht⟩
    · exact ⟨t₀, fun h' => absurd h' h⟩
  have infInProof_4 : Fintype.card (ArithmeticHyperbolicCarrier g τ) ≤ Fintype.card (Fin (4 * g ^ 4)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have := Nat.mul_le_mul_left (g ^ 2) hng
    nlinarith [this]
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le infInProof_4
  set M₀ : Matrix (Fin k) (Fin k) (MvPolynomial (ArithmeticHyperbolicCarrier g τ × Fin g) F) :=
    Matrix.of fun i i' => natDegreeIdentity H B t₀ t₁ (I₀ i) (I₀ i') with hOneBound_23
  set matrixMvPolynomial_41 := C ((A₀.det)⁻¹ ^ 2) * M₀.det with algebraMapInProof_171
  have hminImpl : ∀ I, matrixGt N col I = (Matrix.of fun a i => c (I a) i).det * A₀.det := fun I => by
    rw [← Matrix.det_mul]; unfold matrixGt; congr 1
    refine Matrix.ext fun a j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, hA₀]; rw [hc]
  have hMatrixIdentity_23 : ∀ I : Fin k → E, (Matrix.of fun a i => (C (c (I a) i) : MvPolynomial (ArithmeticHyperbolicCarrier g τ × Fin g) F)).det =
      C (Matrix.of fun a i => c (I a) i).det := fun I => by rw [RingHom.map_det]; rfl
  have key : ∀ I I', C (matrixGt N col I * matrixGt N col I') * matrixMvPolynomial_41 =
      (Matrix.of fun a b => natDegreeIdentity H B t₀ t₁ (I a) (I' b)).det := fun I I' => by
    rw [matrixIdentity_1305 (natDegreeIdentity H B t₀ t₁) I₀ (fun e i => C (c e i))
      (fun e e' => sumIdentity_304 H B t₀ t₁ I₀ c hleft periodPair e e')
      (fun e e' => sumIdentity_403 H B t₀ t₁ I₀ c hright periodPair e e') I I']
    beta_reduce
    rw [hMatrixIdentity_23, hMatrixIdentity_23, algebraMapInProof_171, hminImpl, hminImpl]
    have hs : (Matrix.of fun a i => c (I a) i).det * A₀.det * ((Matrix.of fun a i => c (I' a) i).det * A₀.det) *
        (A₀.det)⁻¹ ^ 2 = (Matrix.of fun a i => c (I a) i).det * (Matrix.of fun a i => c (I' a) i).det := by
      rw [show (Matrix.of fun a i => c (I a) i).det * A₀.det * ((Matrix.of fun a i => c (I' a) i).det * A₀.det) *
          (A₀.det)⁻¹ ^ 2 = (Matrix.of fun a i => c (I a) i).det * (Matrix.of fun a i => c (I' a) i).det *
            (A₀.det * (A₀.det)⁻¹) ^ 2 by ring, mul_inv_cancel₀ hDetNeZero_2, one_pow, mul_one]
    rw [← mul_assoc, ← map_mul, hs, map_mul, hOneBound_23]; ring
  refine ⟨hk, rename (Prod.map ε id) matrixMvPolynomial_41, ?_, ?_, fun I I' m => ?_⟩
  · intro h0
    have hinj : Function.Injective (Prod.map ε (id : Fin g → Fin g)) := ε.injective.prodMap Function.injective_id
    have hEvalEqPolynomial : matrixMvPolynomial_41 = 0 := rename_injective _ hinj (h0.trans (map_zero _).symm)
    obtain ⟨p, hp⟩ : ∃ p, eval p M₀.det ≠ 0 :=
      evalNeZero H B t₀ t₁ ht₁ hInv hsym finiteIndexInProof_59 hli hH col I₀ c periodPair A₀ (fun i j => rfl) hDetNeZero_2 hKLeG hk
    apply hp
    have := congrArg (eval p) hEvalEqPolynomial
    rw [algebraMapInProof_171, map_mul, eval_C, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (inv_ne_zero hDetNeZero_2))
  · have h1 : M₀.det.IsHomogeneous (∑ _i : Fin k, (2 * Fintype.card τ - 2)) :=
      detIsHomogeneous_2 _ _ fun i i' => isHomogeneousCard H B t₀ t₁ _ _
    have h2 := (isHomogeneous_C (ArithmeticHyperbolicCarrier g τ × Fin g) ((A₀.det)⁻¹ ^ 2)).mul h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, zero_add] at h2
    convert h2.rename_isHomogeneous (f := Prod.map ε id) using 1
    exact Nat.mul_comm _ _
  · refine ⟨(sumAlgEquiv ℤ (Fin (4 * g ^ 4) × E) (τ → E × E)
      (Matrix.of fun a b => evalIdentity_2 t₀ t₁ ε (I a) (I' b)).det).coeff m, ?_, ?_, ?_⟩
    · have := CoeffIsHomogeneousCondition.det ((sumAlgEquiv ℤ (Fin (4 * g ^ 4) × E) (τ → E × E)).toRingHom.mapMatrix
        (Matrix.of fun a b => evalIdentity_2 t₀ t₁ ε (I a) (I' b))) fun a b => sumAlgEquivEvalIdentity t₀ t₁ ε _ _
      rw [← RingHom.map_det] at this
      simpa using this m
    · have hdetImpl := (boundedDegree_2 ((Fin (4 * g ^ 4) × E) ⊕ (τ → E × E)) (Fin k) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Matrix.of fun a b => evalIdentity_2 t₀ t₁ ε (I a) (I' b)) fun a b => boundedDegreeCard_12 t₀ t₁ ε (I a) (I' b)
      have hcoImpl := (boundedDegree_2 (Fin (4 * g ^ 4) × E) (τ → E × E) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hdetImpl m
      refine (boundedDegree_2 (τ → E × E) (τ → E × E) _ _ _ 0).1 ?_ hcoImpl
      rw [Fintype.card_fin]
      have differentiableAtInProof_33 := hG.1
      have hE : Fintype.card E ≤ G^[0] s := by simp; omega
      have hg0 : g ≤ G^[0] s := by simp; omega
      have hEE := differentiableAtInProof_33.mulLeMax hE hE
      have hgg := differentiableAtInProof_33.mulLeMax hg0 hg0
      have hn1 : Fintype.card τ ≤ G^[0 + 1] s := hng.trans (by rw [sq]; exact hgg)
      have hpowImpl := differentiableAtInProof_33.derivIdealSheafIterate_pow_le hEE hn1
      have h3 : ∀ x, x ≤ G^[2] s → x ≤ G^[3] s := fun x hx => differentiableAtInProof_33.up hx (by norm_num)
      have hX1 := differentiableAtInProof_33.powBoundInProof_54 s
      have hPowEqPowLePowRight_42 := h3 _ hpowImpl
      have hn3 := h3 _ (differentiableAtInProof_33.up hn1 (by norm_num))
      have hg3 := h3 _ (differentiableAtInProof_33.up (show g ^ 2 ≤ G^[0 + 1] s by rw [sq]; exact hgg) (by norm_num))
      have hk3 : k ≤ G^[3] s := hKLeG.trans ((show g ≤ s by omega).trans (differentiableAtInProof_33.bLePow 3 s))
      have h6Impl : 6 * G^[3] s ≤ G^[3] s * G^[3] s := Nat.mul_le_mul_right _ (by omega)
      have hsum : 2 * Fintype.card τ + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2 + g ^ 2 + k ≤
          G^[3] s * G^[3] s := by omega
      have ecInProof_2 := differentiableAtInProof_33.mulLeMax (le_refl (G^[3] s)) (le_refl (G^[3] s))
      have hLeReflIdentity_3 := differentiableAtInProof_33.mulLeMax (differentiableAtInProof_33.up (le_refl (G^[3] s)) (by norm_num : 3 ≤ 3 + 1)) ecInProof_2
      exact hG.le ((Nat.mul_le_mul hk3 hsum).trans hLeReflIdentity_3) (by norm_num)
    · have hsub : (fun q : Fin (4 * g ^ 4) × Fin g => ∑ e, C (H e q.2) * X (q.1, e)) ∘ Prod.map ε id =
          mvPolynomialInProof_50 (κ := Fin (4 * g ^ 4)) H ε := rfl
      rw [← coeff_C_mul, aeval_rename, hsub]
      have h2 : C (matrixGt N col I * matrixGt N col I') * aeval (mvPolynomialInProof_50 H ε) matrixMvPolynomial_41 =
          aeval (mvPolynomialInProof_50 H ε) (C (matrixGt N col I * matrixGt N col I') * matrixMvPolynomial_41) := by
        simp only [map_mul, aeval_C, algebraMap_eq]
      rw [h2, key, AlgHom.map_det]
      have h3 : (aeval (mvPolynomialInProof_50 H ε)).mapMatrix (Matrix.of fun a b => natDegreeIdentity H B t₀ t₁ (I a) (I' b)) =
          (mvPolynomialInProof_225 H B).mapMatrix (Matrix.of fun a b => evalIdentity_2 t₀ t₁ ε (I a) (I' b)) :=
        Matrix.ext fun a b => by
          rw [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, Matrix.of_apply,
            Matrix.of_apply, aevalEqPow]
      rw [h3, ← RingHom.map_det]
      simp only [mvPolynomialInProof_225, RingHom.comp_apply, coeff_map]
      rfl

end Arithmetic.AbelianHeights.ThetaNullHeight
