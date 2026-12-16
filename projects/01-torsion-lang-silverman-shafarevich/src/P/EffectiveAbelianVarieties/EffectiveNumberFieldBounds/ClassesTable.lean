import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.FinFunctionFinEquivComputable

namespace ExplicitAbelianVarieties.ComputableConditionCondition

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory ComputableAlgebraicNumbers.affineHeightIdeal IntermediateField

noncomputable def classesTable (g k m : ℕ) (C : List ℕ) (W : List (List AlgebraicNumbers)) (ν : List AlgebraicNumbers) (V : List (List AlgebraicNumbers))
    (O : List AlgebraicNumbers) (F : List (List AlgebraicNumbers)) : SpacePtsConditionCondition g k m where
  classes := {a | (finFunctionFinEquivProdCongr g k a : ℕ) ∈ C}
  table l := subInProof_8 (finFunctionFinEquivProdCongr _ _) (W.getD (finFunctionFinEquivProdCongr _ _ l) [])
  intermediateFieldInProof_3 := subInProof_8 (finFunctionFinEquivProdCongr g 8) ν
  value i := subInProof_8 (finFunctionFinEquivProdCongr _ _) (V.getD i [])
  origin i := O.getD i 0
  formsImpl := F.map (subInProof_8 finFunctionFinEquiv)

variable {α : Type} [Primcodable α] {g k m n r s d : α → ℕ}

theorem computableGtMul_3 (hg : Computable g) (hk : Computable k) :
    Computable fun a => denseInProof (g a) (16 * k a) :=
  (mul (add hg (const 1)) (pow (mul (add hg (const 1)) (pow (mul (const 16) hk) (const 2))) hg)).of_eq fun _ =>
    (denseInProof.eq_1 ..).symm

theorem computableGt_10 (hg : Computable g) (hk : Computable k) : Computable fun a => denseInProof_2 (g a) (k a) :=
  (mul (mul (const 16) hk) (computableGtMul_3 hg hk)).of_eq fun _ => (denseInProof_2.eq_1 ..).symm

theorem computablePredEqLift_2 {x y c : α → ℕ} (hg : Computable g) (hr : Computable r) (hs : Computable s)
    (hx : Computable x) (hy : Computable y) (hc : Computable c) :
    ComputablePred fun a => lift (g a) (r a) (x a) = c a • lift (g a) (s a) (y a) :=
  (computablePredEqLift hg hr hs hx hy hc (const 0)).of_eq fun _ => by simp only [zero_smul, add_zero, exists_const]

theorem computablePredEqZero {x : α → ℕ} (hg : Computable g) (hr : Computable r) (hx : Computable x) :
    ComputablePred fun a => lift (g a) (r a) (x a) = 0 :=
  (computablePredEqLift_2 hg hr hr hx hx (const 0)).of_eq fun _ => by rw [zero_smul]

variable [Primcodable AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass] (D : PrimcodableAlgebraicNumbersTableData) {C : α → List ℕ} {W V F : α → List (List AlgebraicNumbers)} {ν O : α → List AlgebraicNumbers}
  (hg : Computable g) (hk : Computable k) (hm : Computable m) (hn : Computable n) (hr : Computable r)
  (hs : Computable s) (hd : Computable d) (hC : Computable C) (hW : Computable W) (hV : Computable V)
  (hF : Computable F) (hν : Computable ν) (hO : Computable O)

omit [PrimcodableAlgebraicNumbersClass] in
include D hs hW hV in
theorem computablePredEqSubmodule {ι : α → Type} (e : ∀ a, ι a ≃ Fin (s a)) : ComputablePred fun a =>
    Submodule.span AlgebraicNumbers (subInProof_8 (e a) '' {u | u ∈ V a}) = Submodule.span AlgebraicNumbers (subInProof_8 (e a) '' {u | u ∈ W a}) := by
  have k {V W : α → List (List AlgebraicNumbers)} (hV : Computable V) (hW : Computable W) := computablePredGt_3
    (r := fun a u => subInProof_8 (e a) u ∈ Submodule.span AlgebraicNumbers (subInProof_8 (e a) '' {u | u ∈ W a}))
    ((computablePredGt D.span (evalEqZero (hs.comp .fst) (evalEqZero .snd (hW.comp .fst)))).of_eq fun x => (depMemSubmodule (e x.1)).symm) hV
  exact (computablePredGt_2 (k hV hW) (k hW hV)).of_eq fun a => by
    simp only [le_antisymm_iff, Submodule.span_le, Set.image_subset_iff]
    rfl

omit [PrimcodableAlgebraicNumbersClass] in
include D hg hk hm hr hs hC hW hV in
theorem computablePredEqSubmodule_2 : ComputablePred fun a =>
    Submodule.span AlgebraicNumbers (Set.range fun i : Fin (m a) => subInProof_8 (finFunctionFinEquivProdCongr (g a) (s a)) ((V a).getD i [])) =
      Submodule.span AlgebraicNumbers ((fun b l => subInProof_8 (finFunctionFinEquivProdCongr (g a) (r a)) ((W a).getD (finFunctionFinEquivProdCongr _ _ l) []) b) ''
        {b | ∀ z, (finFunctionFinEquivProdCongr (g a) (k a) z : ℕ) ∈ C a →
          (k a : ℤ) ∣ (SpanBoundArithmeticActionCondition.up b).1 ⬝ᵥ (SpanBoundArithmeticActionCondition.up z).2 - (SpanBoundArithmeticActionCondition.up b).2 ⬝ᵥ (SpanBoundArithmeticActionCondition.up z).1}) := by
  classical
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := computableGt .fst
  have p := computablePredGt_7 (computablePredInProof (evalMembership .snd (hC.comp π)) (computablePredGt_8 (natCast (hk.comp π))
    (computableGtLift (hg.comp π) (hr.comp π) (hk.comp π) (snd .fst) .snd))) ((computableGtRange_3 hg hk).comp .fst)
  have c := map ((computableGtRange_3 hg hs).comp .fst) (h := fun (x : α × ℕ) l => ((W x.1).getD l []).getD x.2 0)
    (by fun_prop)
  refine (computablePredEqSubmodule D (mul (pow hs hg) (pow hs hg)) (computableGt_12 (computableGtFilter_2 (computableGtRange_3 hg hr) p) c)
    (computableGt_12 (computableGtRange hm) (computableGtGetD (hV.comp .fst) .snd (const [])))
      fun a => finFunctionFinEquivProdCongr (g a) (s a)).of_eq fun a => Eq.congr (congrArg _ ?_) (congrArg _ ?_)
  · simp [Set.ext_iff, Fin.exists_iff]
  · ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, List.mem_filter, exists_exists_and_eq_and, and_assoc,
      decide_eq_true_eq, ← rangeIff_9 (finFunctionFinEquivProdCongr _ _), ← rangeIff_5 (finFunctionFinEquivProdCongr _ _), ← liftIdentity_7,
      funext_iff, subInProof_8, rangeIdentity_82]

include D hg hm hs hd hV hF in
theorem algebraicNumbersIffSubmodule : ComputablePred fun a => ∀ v : (Fin (d a) → Fin (m a)) → AlgebraicNumbers,
    (∀ l, ∑ μ, v μ * ∏ j, subInProof_8 (finFunctionFinEquivProdCongr (g a) (s a)) ((V a).getD (μ j) []) l = 0) ↔
      v ∈ Submodule.span AlgebraicNumbers {Q | Q ∈ (F a).map (subInProof_8 finFunctionFinEquiv)} := by
  have c : Computable fun x : (α × ℕ) × ℕ =>
    ((List.range (d x.1.1)).map fun j => ((V x.1.1).getD (signType (m x.1.1) x.2 j) []).getD x.1.2 0).prod := by fun_prop
  have L := computableGt_12 (computableGtRange_3 hg hs) (computableGt_12 (computableGtRange ((pow hm hd).comp .fst)) c)
  refine (computablePredGt D.kernel (evalEqZero (pow hm hd) (evalEqZero L hF))).of_eq fun a => (submoduleIff_49 finFunctionFinEquiv).symm.trans
    (forall_congr' fun v => iff_congr ?_ (by simp only [List.mem_map]; rfl))
  have p : ∀ f : ℕ → AlgebraicNumbers, ((List.range (d a)).map f).prod = ∏ j : Fin (d a), f j := fun f => Finset.prod_range f
  simp only [List.forall_mem_map, ← rangeIff_5 (finFunctionFinEquivProdCongr _ _), dotProduct, subInProof_8, rangeIdentity_82, p,
    signTypeIdentity]

omit [PrimcodableAlgebraicNumbersClass] in
include hg hk hm hr hs hW hV hν hO in
theorem getDIdentity_6 : ComputablePred fun a => ∀ l, SpanBoundArithmeticActionCondition.up l = 0 →
    (∀ i : Fin (m a), subInProof_8 (finFunctionFinEquivProdCongr (g a) (s a)) ((V a).getD i []) l = (O a).getD i 0) ∧
      ∀ b b', SpanBoundArithmeticActionCondition.up b' = k a • SpanBoundArithmeticActionCondition.up b → subInProof_8 (finFunctionFinEquivProdCongr (g a) (r a)) ((W a).getD (finFunctionFinEquivProdCongr _ _ l) []) b' =
        subInProof_8 (finFunctionFinEquivProdCongr (g a) 8) (ν a) b := by
  have π : Computable fun x : ((α × ℕ) × ℕ) × ℕ => x.1.1.1 := computableGt (computableGt .fst)
  have p := computablePredInProof (computablePredEqLift_2 (hg.comp π) (hr.comp π) (const 8) .snd (snd .fst) (hk.comp π))
    (computablePredIdentity (computableGtGetD (computableGtGetD (hW.comp π) (snd (computableGt .fst)) (const [])) .snd (const 0)) (computableGtGetD (hν.comp π) (snd .fst) (const 0)))
  have q := computablePredGt_3 (r := fun (x : α × ℕ) i => ((V x.1).getD i []).getD x.2 0 = (O x.1).getD i 0)
    (computablePredIdentity (by fun_prop) (by fun_prop)) (computableGtRange (hm.comp .fst))
  refine (computablePredGt_7 (computablePredInProof (computablePredEqZero (hg.comp .fst) (hs.comp .fst) .snd) (computablePredGt_2 q
    (computablePredGt_7 (computablePredGt_7 p ((computableGtRange_3 hg hr).comp (computableGt .fst)))
      ((computableGtRange_3 hg (const 8)).comp .fst)))) (computableGtRange_3 hg hs)).of_eq fun a => ?_
  simp only [← rangeIff_5 (finFunctionFinEquivProdCongr _ _), ← rangeIff_5 (Equiv.refl (Fin (m a))), ← liftIdentity_7,
    subInProof_8, Equiv.refl_apply]

omit [PrimcodableAlgebraicNumbersClass] in
include D hg hn hν in
theorem computablePredGt_15 : ComputablePred fun a => ToLexCondition_2 (n a) (subInProof_8 (finFunctionFinEquivProdCongr (g a) 8) (ν a)) := by
  classical
  have c := computableGtRange_3 hg (const 8)
  have p := computablePredEqLift (hg.comp (computableGt (Computable.fst (α := α × ℕ)))) (const 8) (const 8) .snd (snd .fst)
    (const 1) (const 2)
  have L := computableGt_12 (computableGtFilter_2 (c.comp .fst) p) (computableGtGetD (hν.comp (computableGt .fst)) .snd (const 0))
  have q := computablePredGt D.existsDominatesLocalRing
    (evalEqZero (hn.comp (computableGt .fst)) (evalEqZero (computableGtGetD (hν.comp (computableGt .fst)) .snd (const 0)) (L.comp .fst)))
  refine (computablePredGt_7 (computablePredGt_7 q (c.comp .fst)) c).of_eq fun a => ?_
  simp only [← rangeIff_5 (finFunctionFinEquivProdCongr _ _), ← rangeIff_9 (finFunctionFinEquivProdCongr _ _), ← liftIdentity_7, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

include D hg hk hm hn hr hs hC hV in
theorem getDIdentity_2 : ComputablePred fun a => ∀ l z, (finFunctionFinEquivProdCongr (g a) (k a) z : ℕ) ∈ C a →
    ∀ t : (Fin (g a) → ℤ) × (Fin (g a) → ℤ), SpanBoundArithmeticActionCondition.up l = r a • (SpanBoundArithmeticActionCondition.up z + k a • t) →
      ∀ i j : Fin (m a), PrimeAlgebraicNumbersCondition_2 (n a)
      (subInProof_8 (finFunctionFinEquivProdCongr (g a) (s a)) ((V a).getD i []) l / subInProof_8 (finFunctionFinEquivProdCongr (g a) (s a)) ((V a).getD j []) l) := by
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := computableGt .fst
  have u := computablePredGt D.formallyUnramifiedLocalization (g := fun x : ((α × ℕ) × ℕ) × ℕ => (n x.1.1.1,
    ((V x.1.1.1).getD x.1.2 []).getD x.1.1.2 0 / ((V x.1.1.1).getD x.2 []).getD x.1.1.2 0)) (by fun_prop)
  have q := computablePredGt_7 (computablePredGt_7 u (computableGtRange (hm.comp π))) (computableGtRange (hm.comp .fst))
  refine (computablePredGt_7 (computablePredGt_7 (computablePredInProof (evalMembership .snd (hC.comp π)) (computablePredInProof
    (computablePredEqLift (hg.comp π) (hs.comp π) (hk.comp π) (snd .fst) .snd (hr.comp π) (hk.comp π))
      (computablePredGt q .fst))) ((computableGtRange_3 hg hk).comp .fst)) (computableGtRange_3 hg hs)).of_eq fun a => ?_
  simp only [← rangeIff_5 (finFunctionFinEquivProdCongr _ _), ← rangeIff_5 (Equiv.refl (Fin (m a))), ← liftIdentity_7,
    subInProof_8, Equiv.refl_apply, forall_exists_index]

include D hg hk hm hn hC hW hV hF hν hO in
theorem computablePredGtClassesTable {β : α → AlgebraicNumbers} (hβ : Computable β) : ComputablePred fun a =>
    (classesTable (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).IsAdmissibleImpl ℚ⟮β a⟯ (n a) := by
  have N := mul (const 16) hk
  have T := mul N (computableGt_10 hg hk)
  have μ {l : α × ℕ → AlgebraicNumbers} (hl : Computable l) := computablePredGt D.rootIff_2 (evalEqZero (hβ.comp .fst) hl)
  have z := computablePredGt_4 (r := fun a z => z ∈ C a ∧ lift (g a) (k a) z = 0) (computablePredGt_2 (evalMembership .snd (hC.comp .fst))
    (computablePredEqZero (hg.comp .fst) (hk.comp .fst) .snd)) (computableGtRange_3 hg hk)
  have o := computablePredGt_7 (μ (computableGtGetD (hO.comp .fst) .snd (const 0))) (computableGtRange hm)
  have f := computablePredGt_7 (computablePredGt_7 (computablePredGt D.rootIff_2 (evalEqZero (hβ.comp (computableGt .fst))
    (computableGtGetD (snd .fst) .snd (const 0)))) (computableGtRange ((pow hm (computableGtMul_3 hg hk)).comp .fst))) hF
  refine (computablePredGt_2 (computablePredGt_2 z (computablePredGt D.table (evalEqZero (evalEqZero hg (evalEqZero N (computableGt_10 hg hk))) hW))) (computablePredGt_2 (computablePredGt_2
    (computablePredEqSubmodule_2 D hg hk hm N T hC hW hV) (algebraicNumbersIffSubmodule D hg hm T (computableGtMul_3 hg hk) hV hF))
      (computablePredGt_2 (computablePredGt_2 o f) (computablePredGt_2 (getDIdentity_6 hg (mul (const 2) hk) hm N T hW hV hν hO) (computablePredGt_2
        (computablePredGt_15 D hg hn hν) (getDIdentity_2 D hg hk hm hn
          (mul (const 4) (computableGt_10 hg hk)) T hC hV)))))).of_eq fun a => ?_
  simp only [← rangeIff_9 (finFunctionFinEquivProdCongr _ _), ← rangeIff_5 finFunctionFinEquiv,
    ← rangeIff_5 (Equiv.refl (Fin (m a))), ← liftIdentity_7]
  exact ⟨fun ⟨⟨p₁, p₂, _, _, p₃⟩, ⟨p₄, p₅⟩, ⟨p₆, denseInProof_16⟩, denseInProof_18, p⟩ => ⟨fun e => p₂ (by simp [denseInProof_2, e]), p₁, p₃, p₄, p₅,
    ⟨p₆, List.forall_mem_map.2 denseInProof_16⟩, denseInProof_18, p.1, p.2⟩, fun h => ⟨⟨h.zero_mem,
      by simp [denseInProof_2, denseInProof, h.ne_zero], by omega, dvd_mul_right _ _, h.evalIdentityLtOfLtOfLe⟩,
        ⟨h.genInProof, h.kernel⟩, ⟨h.mvPolynomialDistinct.1, List.forall_mem_map.1 h.mvPolynomialDistinct.2⟩,
        h.zero, h.distIdentity_20, h.formallyUnramifiedLocalization⟩⟩

end ExplicitAbelianVarieties.ComputableConditionCondition
