import P.BombieriLangHeights.SearchProcedures.Bound

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial V.SchemeSetting Encodable ArithmeticSearchHeightsCondition_2

namespace ArithmeticSearchHeightsCondition_4

variable {α β : Type} [Primcodable α] [Primcodable β] (D : PrimcodableComputablePureREPredData)
include D

theorem computableConstGt {φ ψ : α → (ℕ → ℂ) → ℂ} {op : ℂ → ℂ → ℂ} {Q : (ℕ → ℂ) → Prop}
    (hQ : ComputableEncodeBoundCondition fun (_ : α) z => Q z) (naturalInProof_96 : ∀ z : ℕ → ℂ, Q z ↔ z 0 = op (z 3) (z 1))
    (hφ : VarNatNegPairCases φ) (hψ : VarNatNegPairCases ψ) : VarNatNegPairCases fun a x => op (φ a x) (ψ a x) := by
  refine addGt_93 D (bifGt D hφ hψ) (l := fun _ => [true, false]) (Computable.const _) hQ fun a x => ?_
  simp only [naturalInProof_96, mulIdentityEq_2, addIdentityEq_2, yIdentity]
  exact (encodeIff (G := fun u v => x 0 = op u v)).symm

theorem computableConstGt_2 {φ : α → (ℕ → ℂ) → ℂ} {op : α → ℂ → ℂ} {Q : α → (ℕ → ℂ) → Prop} (hQ : ComputableEncodeBoundCondition Q)
    (naturalInProof_96 : ∀ a z, Q a z ↔ z 0 = op a (z 1)) (hφ : VarNatNegPairCases φ) : VarNatNegPairCases fun a x => op a (φ a x) := by
  refine addGt_93 D (computableGt_107 D hφ) (l := fun _ => [()]) (Computable.const _) hQ fun a x => ?_
  simp only [naturalInProof_96, mulIdentityEq_2, yIdentity]
  exact (qMemV (G := fun u => x 0 = op a u)).symm

theorem addGt_99 (extInProof_5 : SearchProcedureMvPolynomialCondition) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : VarNatNegPairCases φ) (hψ : VarNatNegPairCases ψ) :
    VarNatNegPairCases fun a x => φ a x + ψ a x :=
  computableConstGt D (op := (· + ·)) (aevalEqZero_36 D extInProof_5 (X 0 - (X 3 + X 1))) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem subGt_38 (extInProof_5 : SearchProcedureMvPolynomialCondition) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : VarNatNegPairCases φ) (hψ : VarNatNegPairCases ψ) :
    VarNatNegPairCases fun a x => φ a x - ψ a x :=
  computableConstGt D (op := (· - ·)) (aevalEqZero_36 D extInProof_5 (X 0 - (X 3 - X 1))) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem mulLeMax_4 (extInProof_5 : SearchProcedureMvPolynomialCondition) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : VarNatNegPairCases φ) (hψ : VarNatNegPairCases ψ) :
    VarNatNegPairCases fun a x => φ a x * ψ a x :=
  computableConstGt D (op := (· * ·)) (aevalEqZero_36 D extInProof_5 (X 0 - X 3 * X 1)) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem andSubEqZeroGt (extInProof_5 : SearchProcedureMvPolynomialCondition) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : VarNatNegPairCases φ) (hψ : VarNatNegPairCases ψ) :
    VarNatNegPairCases fun a x => φ a x / ψ a x := by
  have hQ : ComputableEncodeBoundCondition fun (_ : α) (z : ℕ → ℂ) => (z 1 = 0 ∧ z 0 = 0) ∨ (¬ z 1 = 0 ∧ z 0 * z 1 = z 3) :=
    encodeInProof_2 (D.or (D.and (aevalEqZero_36 D extInProof_5 (X 1)) (aevalEqZero_36 D extInProof_5 (X 0)))
      (D.and (aevalEqZero_39 D extInProof_5 (X 1)) (aevalEqZero_36 D extInProof_5 (X 0 * X 1 - X 3)))) fun _ z => by
        simp [sub_eq_zero]
  refine computableConstGt D (op := (· / ·)) hQ (fun z => ?_) hφ hψ
  by_cases h : z 1 = 0
  · simp [h]
  · simp [h, eq_div_iff h]

theorem varComputableGt_2 (IsDomainHenselianLocalRingCondition : PrimcodableComputableVarREPredData) {f : α → ℕ} (hf : Computable f) : VarNatNegPairCases fun a x => x (f a) :=
  encodeInProof_2 (D.zero (IsDomainHenselianLocalRingCondition.sub (IsDomainHenselianLocalRingCondition.var (f := fun _ : α => 0) (Computable.const 0))
    (IsDomainHenselianLocalRingCondition.var (f := fun a => f a + 1) (by fun_prop)))).1 fun a x => by simp [sub_eq_zero]

theorem varComputableGt (IsDomainHenselianLocalRingCondition : PrimcodableComputableVarREPredData) {f : α → ℤ} (hf : Computable f) : VarNatNegPairCases fun a (_ : ℕ → ℂ) => (f a : ℂ) :=
  encodeInProof_2 (D.zero (IsDomainHenselianLocalRingCondition.sub (IsDomainHenselianLocalRingCondition.var (f := fun _ : α => 0) (Computable.const 0)) (IsDomainHenselianLocalRingCondition.int hf))).1
    fun a x => by simp [sub_eq_zero]

theorem powGt_50 (IsDomainHenselianLocalRingCondition : PrimcodableComputableVarREPredData) {φ : α → (ℕ → ℂ) → ℂ} {n : α → ℕ} (hφ : VarNatNegPairCases φ) (hn : Computable n) :
    VarNatNegPairCases fun a x => φ a x ^ n a := by
  have hP : SearchProcedureComputableCondition fun a => (X 0 - ∏ _i ∈ Finset.range (n a), X 1 : MvPolynomial ℕ ℤ) :=
    IsDomainHenselianLocalRingCondition.sub (IsDomainHenselianLocalRingCondition.var (f := fun _ : α => 0) (Computable.const 0))
      (IsDomainHenselianLocalRingCondition.prod (p := fun _ : α × ℕ => (X 1 : MvPolynomial ℕ ℤ)) hn
        (IsDomainHenselianLocalRingCondition.var (f := fun _ : α × ℕ => 1) (Computable.const 1)))
  exact computableConstGt_2 D (op := fun a u => u ^ n a) (D.zero hP).1 (fun a z => by simp [sub_eq_zero]) hφ

theorem mvPolynomialVarGt (IsDomainHenselianLocalRingCondition : PrimcodableComputableVarREPredData) {c : α → SearchProcedure} {φ : α × ℕ → (ℕ → ℂ) → ℂ} (hc : Computable c) (hφ : VarNatNegPairCases φ) :
    VarNatNegPairCases fun a x => (c a).val fun i => φ (a, i) x := by
  have h0 : SearchProcedureComputableCondition fun a => (c a).val (X : ℕ → MvPolynomial ℕ ℤ) := ⟨c, hc, fun _ => rfl⟩
  have h1 : SearchProcedureComputableCondition fun q : α × ℕ => (X (2 * q.2 + 1) : MvPolynomial ℕ ℤ) := IsDomainHenselianLocalRingCondition.var (by fun_prop)
  have hP := IsDomainHenselianLocalRingCondition.sub (IsDomainHenselianLocalRingCondition.var (f := fun _ : α => 0) (Computable.const 0)) (IsDomainHenselianLocalRingCondition.subst h0 h1)
  refine addGt_93 D hφ (l := fun a => List.range (bound (c a))) (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtRange (computableGtBound hc))
    (D.zero hP).1 fun a x => ?_
  simp only [map_sub, aeval_X, aevalInProof_20, mulIdentityEq_2, addIdentity_38, encodeEqN, List.mem_range, sub_eq_zero]
  constructor
  · intro h
    exact ⟨fun i => φ (a, i) fun i => x (i + 1), fun i _ => rfl, h⟩
  · rintro ⟨y, hy, h⟩
    rw [h]
    exact labelEq _ fun m hm i hi => hy i (iLtBound _ m hm i hi)

theorem sumGt_36 {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} (hφ : VarNatNegPairCases φ) (hl : Computable l) :
    VarNatNegPairCases fun a x => ((l a).map fun b => φ (a, b) x).sum := by
  refine addGt_93 D hφ hl (valueEqZero_681 D (P := fun a => searchProcedure_11 ((l a).map encode)) (computableGtSearchProcedure_4 hl))
    fun a x => ?_
  simp only [searchProcedureEqSum, List.map_map, Function.comp_def, mulIdentityEq_2, addIdentity_38, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := β) k).elim 0 fun b => φ (a, b) fun i => x (i + 1), fun b _ => by simp [encodek], ?_⟩
    rw [h]
    congr 1
    exact List.map_congr_left fun b _ => by simp [encodek]
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    exact List.map_congr_left hy

theorem prodGt_50 {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} (hφ : VarNatNegPairCases φ) (hl : Computable l) :
    VarNatNegPairCases fun a x => ((l a).map fun b => φ (a, b) x).prod := by
  refine addGt_93 D hφ hl (valueEqZero_681 D (P := fun a => searchProcedure ((l a).map encode)) (computableGtSearchProcedure_3 hl))
    fun a x => ?_
  simp only [searchProcedureEqProd, List.map_map, Function.comp_def, mulIdentityEq_2, addIdentity_38, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := β) k).elim 0 fun b => φ (a, b) fun i => x (i + 1), fun b _ => by simp [encodek], ?_⟩
    rw [h]
    congr 1
    exact List.map_congr_left fun b _ => by simp [encodek]
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    exact List.map_congr_left hy

theorem matrixGt_40 (IsDomainHenselianLocalRingCondition : PrimcodableComputableVarREPredData) {n : α → ℕ} {φ : α × ℕ × ℕ → (ℕ → ℂ) → ℂ} (hn : Computable n) (hφ : VarNatNegPairCases φ) :
    VarNatNegPairCases fun a x => (Matrix.of fun i j : Fin (n a) => φ (a, i, j) x).det := by
  have hP : SearchProcedureComputableCondition fun a => (X 0 - (Matrix.of fun i j : Fin (n a) =>
      (X (2 * encode ((i : ℕ), (j : ℕ)) + 1) : MvPolynomial ℕ ℤ)).det) :=
    IsDomainHenselianLocalRingCondition.sub (IsDomainHenselianLocalRingCondition.var (f := fun _ : α => 0) (Computable.const 0))
      (IsDomainHenselianLocalRingCondition.det hn (IsDomainHenselianLocalRingCondition.var (f := fun q : α × ℕ × ℕ => 2 * encode (q.2.1, q.2.2) + 1) (by fun_prop)))
  refine addGt_93 D hφ (l := fun a => mvPolynomialLeCard (n a)) (computableGt_77 hn) (D.zero hP).1 fun a x => ?_
  simp only [map_sub, aeval_X, eval_det, mulIdentityEq_2, addIdentity_38, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := ℕ × ℕ) k).elim 0 fun q => φ (a, q) fun i => x (i + 1),
      fun q _ => by dsimp only; rw [encodek]; rfl, ?_⟩
    rw [h]
    congr 1
    ext i j
    simp only [Matrix.of_apply, encodek]
    rfl
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact hy _ (liftIff_2 i.2 j.2)

theorem sumGtProd {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {φ : α × β → (ℕ → ℂ) → ℂ}
    (he : ComputableMultisetCondition e) (hφ : VarNatNegPairCases φ) :
    (VarNatNegPairCases fun a x => ∑ i, φ (a, e a i) x) ∧ VarNatNegPairCases fun a x => ∏ i, φ (a, e a i) x := by
  obtain ⟨L, hL, hLe⟩ := he
  refine ⟨evalIdentity_37 (sumGt_36 D hφ hL) fun a x => ?_, evalIdentity_37 (prodGt_50 D hφ hL) fun a x => ?_⟩
  · rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, hLe, Multiset.map_map]
    rfl
  · rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← Multiset.map_coe, hLe, Multiset.map_map]
    rfl

theorem evalIdentitySubalgebraMatrixGt {φ : α → (ℕ → ℂ) → ℂ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hφ : VarNatNegPairCases φ) (hψ : VarNatNegPairCases ψ) :
    VarNatNegPairCases fun (p : α × ℕ) x => logGtRec (φ p.1 x) (fun i => ψ (p.1, i) x) p.2 := by
  refine evalIdentity_37 (andPureGt D (b := fun p : α × ℕ => p.2 = 0) (ComputableAlgebraicNumbers.affineHeightIdeal.computablePredIdentity Computable.snd (Computable.const 0))
    (hvComputableGt D (f := (Prod.fst : α × ℕ → α)) (v := Prod.snd) hφ Computable.fst Computable.snd)
    (hvComputableGt D (f := fun p : α × ℕ => (p.1, p.2 - 1)) (v := Prod.snd) hψ (by fun_prop) Computable.snd))
    fun p x => ?_
  obtain ⟨a, _ | k⟩ := p <;> rfl

theorem computableGetDGt (IsDomainHenselianLocalRingCondition : PrimcodableComputableVarREPredData) {T : α → List ℕ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hT : Computable T) (hψ : VarNatNegPairCases ψ) :
    VarNatNegPairCases fun (p : α × ℕ) x => comapEqValuation (T p.1) (fun i => ψ (p.1, i) x) p.2 := by
  have hg : Computable fun p : α × ℕ => (p.1, (T p.1).getD p.2 0) :=
    Computable.fst.pair (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtGetD (hT.comp Computable.fst) Computable.snd (Computable.const 0))
  refine evalIdentity_37 (andPureGt D (b := fun p : α × ℕ => p.2 < (T p.1).length)
    (ComputableAlgebraicNumbers.affineHeightIdeal.prodIff Computable.snd (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt_3 (hT.comp Computable.fst)))
    (hvComputableGt D (f := fun p : α × ℕ => (p.1, (T p.1).getD p.2 0)) (v := Prod.snd) hψ hg Computable.snd)
    (varComputableGt D IsDomainHenselianLocalRingCondition (f := fun _ : α × ℕ => (0 : ℤ)) (Computable.const 0))) fun p x => ?_
  simp only [SearchHeights.comapEqValuation, getDIdentity_4]
  split_ifs <;> simp

end ArithmeticSearchHeightsCondition_4

end Arithmetic.SearchHeights
