import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.ComputablePredNeClassesTable

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory ComputableAlgebraicNumbers.affineHeightIdeal IntermediateField ComputableConditionCondition

theorem prodIdentity_151 {X : Type} {m m' d : ℕ} (P : List X) (o : Fin m → AlgebraicNumbers) (v : Fin m → X → AlgebraicNumbers)
    (v' : Fin m' → X → AlgebraicNumbers) : (∃ G : Fin m' → (Fin d → Fin m) → AlgebraicNumbers, (∃ i, ∑ μ, G i μ * ∏ t, o (μ t) ≠ 0) ∧
      ∀ p ∈ P, ∀ i j, (∑ μ, G i μ * ∏ t, v (μ t) p) * v' j p = (∑ μ, G j μ * ∏ t, v (μ t) p) * v' i p) ↔
    ∃ i, (fun b : Fin m' × (Fin d → Fin m) => (if b.1 = i then 1 else 0) * ∏ t, o (b.2 t)) ∉ Submodule.span AlgebraicNumbers
      {r | ∃ p ∈ P, ∃ i j, (fun b : Fin m' × (Fin d → Fin m) =>
        ((if b.1 = i then v' j p else 0) - if b.1 = j then v' i p else 0) * ∏ t, v (b.2 t) p) = r} := by
  have e (G : Fin m' × (Fin d → Fin m) → AlgebraicNumbers) (i) (c : AlgebraicNumbers) (f : (Fin d → Fin m) → AlgebraicNumbers) :
      (G ⬝ᵥ fun b => (if b.1 = i then c else 0) * f b.2) = (∑ μ, G (i, μ) * f μ) * c := by
    simp [dotProduct, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc, mul_comm c]
  have e' (G : Fin m' × (Fin d → Fin m) → AlgebraicNumbers) (i j) (c c' : AlgebraicNumbers) (f : (Fin d → Fin m) → AlgebraicNumbers) :
      (G ⬝ᵥ fun b => ((if b.1 = i then c else 0) - if b.1 = j then c' else 0) * f b.2) =
        (∑ μ, G (i, μ) * f μ) * c - (∑ μ, G (j, μ) * f μ) * c' := by
    rw [← e, ← e, ← dotProduct_sub]
    exact congrArg _ (funext fun b => sub_mul _ _ _)
  simp only [valueEqZero_206, not_forall, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  refine ⟨fun ⟨G, ⟨i, z⟩, h⟩ => ⟨i, fun b => G b.1 b.2, ?_, by rwa [e _ _ _ fun μ => ∏ t, o (μ t), mul_one]⟩,
    fun ⟨i, G, h, z⟩ => ⟨fun i μ => G (i, μ), ⟨i, by rwa [e _ _ _ fun μ => ∏ t, o (μ t), mul_one] at z⟩,
      fun p m i j => ?_⟩⟩
  · rintro _ p m i j rfl
    rw [e' _ _ _ _ _ fun μ => ∏ t, v (μ t) p, h p m, sub_self]
  · exact sub_eq_zero.1 ((e' G i j _ _ fun μ => ∏ t, v (μ t) p).symm.trans (h _ p m i j rfl))

noncomputable def evalIdentity_2 (V : List (List AlgebraicNumbers)) (i l : ℕ) : AlgebraicNumbers := (V.getD i []).getD l 0

theorem evalIdentityMemFlatten (V : List (List AlgebraicNumbers)) (i l : ℕ) : evalIdentity_2 V i l ∈ 0 :: V.flatten := by
  unfold evalIdentity_2
  rcases lt_or_ge l (V.getD i []).length with h | h
  · rcases lt_or_ge i V.length with k | k
    · refine .tail _ (List.mem_flatten.2 ⟨V.getD i [], ?_, List.getD_eq_getElem _ _ h ▸ List.getElem_mem h⟩)
      exact List.getD_eq_getElem _ _ k ▸ List.getElem_mem k
    · rw [List.getD_eq_default _ _ k] at h
      exact absurd h (Nat.not_lt_zero _)
  · exact List.getD_eq_default _ _ h ▸ .head _

section
variable {g s : ℕ} {P : List (ℕ × ℕ)} (h : P ⊆ List.range (s ^ g * s ^ g) ×ˢ List.range (s ^ g * s ^ g))
  {φ : ℕ × ℕ → Prop}

def mvPolynomialLeCard (g s : ℕ) (P : List (ℕ × ℕ)) : Set (toLexInProof (Fin g) s × toLexInProof (Fin g) s) :=
  {p | ((finFunctionFinEquivProdCongr g s p.1 : ℕ), (finFunctionFinEquivProdCongr g s p.2 : ℕ)) ∈ P}

include h

theorem iffMemProductMemRange : (∀ p ∈ mvPolynomialLeCard g s P, φ (finFunctionFinEquivProdCongr g s p.1, finFunctionFinEquivProdCongr g s p.2)) ↔ ∀ p ∈ P, φ p := by
  refine ⟨fun k p m => ?_, fun k p m => k _ m⟩
  obtain ⟨a, b⟩ := List.mem_product.1 (h m)
  simpa using k ((finFunctionFinEquivProdCongr g s).symm ⟨_, List.mem_range.1 a⟩, (finFunctionFinEquivProdCongr g s).symm ⟨_, List.mem_range.1 b⟩)
    (by simpa [mvPolynomialLeCard] using m)

theorem iffNot : (∃ p ∈ mvPolynomialLeCard g s P, φ (finFunctionFinEquivProdCongr g s p.1, finFunctionFinEquivProdCongr g s p.2)) ↔ ∃ p ∈ P, φ p := by
  simpa using (iffMemProductMemRange h (φ := fun p => ¬ φ p)).not

end

theorem algebraicNumbersEqEvalIdentity {g k m m' q d : ℕ} (C C' W W' V V' F F' ν ν' O O') {P : List (ℕ × ℕ)}
    (h : P ⊆ List.range ((16 * k * denseInProof_2 g k) ^ g * (16 * k * denseInProof_2 g k) ^ g) ×ˢ
      List.range ((16 * k * denseInProof_2 g k) ^ g * (16 * k * denseInProof_2 g k) ^ g)) :
    (classesTable g k m C W ν V O F).RealZMODConditionElimCondition (classesTable g k m' C' W' ν' V' O' F') q d (mvPolynomialLeCard _ _ P) ↔
      (∀ x ∈ List.range ((16 * k * denseInProof_2 g k) ^ g * (16 * k * denseInProof_2 g k) ^ g),
        (∃ t, lift g (16 * k * denseInProof_2 g k) x = q • t) → ∃ p ∈ P, p.1 = x) ∧
      ∃ G : Fin m' → (Fin d → Fin m) → AlgebraicNumbers, (∃ i, ∑ μ, G i μ * ∏ t, O.getD (μ t) 0 ≠ 0) ∧ ∀ p ∈ P, ∀ i j : Fin m',
        (∑ μ, G i μ * ∏ t, evalIdentity_2 V (μ t) p.1) * evalIdentity_2 V' j p.2 = (∑ μ, G j μ * ∏ t, evalIdentity_2 V (μ t) p.1) * evalIdentity_2 V' i p.2 := by
  refine and_congr ?_ (exists_congr fun G => and_congr_right' (iffMemProductMemRange h (φ := fun p => ∀ i j : Fin m',
    (∑ μ, G i μ * ∏ t, evalIdentity_2 V (μ t) p.1) * evalIdentity_2 V' j p.2 = (∑ μ, G j μ * ∏ t, evalIdentity_2 V (μ t) p.1) * evalIdentity_2 V' i p.2)))
  simp only [← rangeIff_5 (finFunctionFinEquivProdCongr _ _), ← liftIdentity_7, ← iffNot h]
  exact forall₂_congr fun l _ => ⟨fun ⟨_, m⟩ => ⟨_, m, rfl⟩,
    fun ⟨p, m, e⟩ => ⟨p.2, (finFunctionFinEquivProdCongr _ _).injective (Fin.ext e) ▸ m⟩⟩

variable [Primcodable AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass] {α : Type} [Primcodable α] {g k m m' q d s : α → ℕ} {β : α → AlgebraicNumbers}
  {C C' : α → List ℕ} {W W' V V' F F' : α → List (List AlgebraicNumbers)} {ν ν' O O' : α → List AlgebraicNumbers} {P : α → List (ℕ × ℕ)}

omit [Primcodable AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass] in
theorem algebraMapEqMatrixDependent {σ : Type} [Primcodable σ] {l : α → List σ} {p : α × σ → Prop} (hp : ComputablePred p)
    (hl : Computable l) : ComputablePred fun a => ∃ b ∈ l a, p (a, b) := computablePredGt_4 (r := fun a b => p (a, b)) hp hl

omit [PrimcodableAlgebraicNumbersClass] in
theorem computableGtEvalIdentity {i l : α → ℕ} (hV : Computable V) (hi : Computable i) (hl : Computable l) :
    Computable fun a => evalIdentity_2 (V a) (i a) (l a) := computableGtGetD (computableGtGetD hV hi (const [])) hl (const 0)

theorem algebraicNumbersEqEvalIdentity_2 (hm : Computable m) (hm' : Computable m') (hd : Computable d) (hV : Computable V)
    (hV' : Computable V') (hO : Computable O) (hP : Computable P) : ComputablePred fun a =>
      ∃ G : Fin (m' a) → (Fin (d a) → Fin (m a)) → AlgebraicNumbers, (∃ i, ∑ μ, G i μ * ∏ t, (O a).getD (μ t) 0 ≠ 0) ∧
        ∀ p ∈ P a, ∀ i j : Fin (m' a), (∑ μ, G i μ * ∏ t, evalIdentity_2 (V a) (μ t) p.1) * evalIdentity_2 (V' a) j p.2 =
          (∑ μ, G j μ * ∏ t, evalIdentity_2 (V a) (μ t) p.1) * evalIdentity_2 (V' a) i p.2 := by
  classical
  have n := pow hm hd
  have t := mul hm' n
  have one {σ : Type} [Primcodable σ] {π : σ → α} {i : σ → ℕ} {x : σ → AlgebraicNumbers} (hπ : Computable π) (hi : Computable i)
      (hx : Computable x) : Computable fun y : σ × ℕ => if y.2 / m (π y.1) ^ d (π y.1) = i y.1 then x y.1 else 0 :=
    ComputableAlgebraicNumbers.affineHeightIdeal.computableGt_2 (computablePredIdentity (evalLePow .snd (n.comp (hπ.comp .fst))) (hi.comp .fst)) (hx.comp .fst) (const 0)
  have zMod_3 {σ : Type} [Primcodable σ] {π : σ → α} (hπ : Computable π) : Computable fun y : (σ × ℕ) × ℕ =>
      signType (m (π y.1.1)) (y.1.2 % m (π y.1.1) ^ d (π y.1.1)) y.2 :=
    computableGtSignType (hm.comp (hπ.comp (computableGt .fst))) (isIntegralIdeal (snd .fst) (n.comp (hπ.comp (computableGt .fst)))) .snd
  have w := computableGt_12 (computableGtRange (t.comp (Computable.fst (β := ℕ)))) (computableGtMul_2 (one .fst .snd (const 1)) (computableGtProd (computableGt_12
    (computableGtRange (hd.comp (computableGt .fst))) (computableGtGetD (hO.comp (computableGt (computableGt .fst))) (zMod_3 .fst) (const 0)))))
  have x : Computable fun y : α × (ℕ × ℕ) × ℕ × ℕ => y.2.2 := snd .snd
  have R := computableGt_12 (computableGt_19 hP (computableGt_19 (computableGtRange hm') (computableGtRange hm')))
    (computableGt_12 (computableGtRange (t.comp .fst)) (computableGtMul_2 (computableGtSub_4
      (one .fst (computableGt x) (computableGtEvalIdentity (hV'.comp .fst) (snd x) (snd (computableGt .snd))))
      (one .fst (snd x) (computableGtEvalIdentity (hV'.comp .fst) (computableGt x) (snd (computableGt .snd))))) (computableGtProd (computableGt_12
        (computableGtRange (hd.comp (computableGt .fst))) (computableGtEvalIdentity (hV.comp (computableGt (computableGt .fst))) (zMod_3 .fst) (computableGt (computableGt (snd (computableGt .fst)))))))))
  refine (algebraMapEqMatrixDependent (computablePredGtSpan_2 (t.comp .fst) w (R.comp .fst)).not (computableGtRange hm')).of_eq fun a => ?_
  let e : Fin (m' a) × (Fin (d a) → Fin (m a)) ≃ Fin (m' a * m a ^ d a) :=
    (Equiv.prodCongr (.refl _) finFunctionFinEquiv).trans finProdFinEquiv
  have e₁ (b) : (e b : ℕ) / m a ^ d a = b.1 :=
    congrArg (fun x : Fin _ × Fin _ => (x.1 : ℕ)) (finProdFinEquiv.symm_apply_apply (b.1, finFunctionFinEquiv b.2))
  have e₂ (b) : (e b : ℕ) % m a ^ d a = finFunctionFinEquiv b.2 :=
    congrArg (fun x : Fin _ × Fin _ => (x.2 : ℕ)) (finProdFinEquiv.symm_apply_apply (b.1, finFunctionFinEquiv b.2))
  have p : ∀ f : ℕ → AlgebraicNumbers, ((List.range (d a)).map f).prod = ∏ j : Fin (d a), f j := fun f => Finset.prod_range f
  refine .trans ?_ (prodIdentity_151 (P a) (fun i => (O a).getD i 0) (fun i p => evalIdentity_2 (V a) i p.1)
    fun i p => evalIdentity_2 (V' a) i p.2).symm
  rw [← rangeIff_9 (Equiv.refl _)]
  refine exists_congr fun i => not_congr ((depMemSubmodule e).symm.trans (iff_of_eq (congrArg₂ (fun S v => v ∈ Submodule.span AlgebraicNumbers S) ?_ ?_)))
  · ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and]
    simp only [Prod.exists, List.mem_product, and_assoc, exists_and_left,
      ← rangeIff_9 (Equiv.refl (Fin (m' a))), Equiv.refl_apply]
    refine exists₂_congr fun x y => and_congr_right' (exists₂_congr fun i j => Eq.congr_left (funext fun b => ?_))
    simp only [ComputableConditionCondition.subInProof_8, rangeIdentity_82, e₁, e₂, p, signTypeIdentity, Fin.val_inj]
  · funext b
    simp only [Function.comp, matrixIdentity_127, rangeIdentity_82, e₁, e₂, p, signTypeIdentity, Fin.val_inj, Equiv.refl_apply]

omit [Primcodable AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass] in
theorem xIdentity_221 (hg : Computable g) (hs : Computable s) (hq : Computable q) (hP : Computable P) :
    ComputablePred fun a => ∀ x ∈ List.range (s a ^ g a * s a ^ g a),
      (∃ t, lift (g a) (s a) x = q a • t) → ∃ p ∈ P a, p.1 = x :=
  computablePredGt_7 (computablePredInProof (computablePredIdentity_2 (hg.comp .fst) (hs.comp .fst) .snd (hq.comp .fst))
    (algebraMapEqMatrixDependent (computablePredIdentity (computableGt .snd) (snd .fst)) (hP.comp .fst))) (computableGtRange_3 hg hs)

theorem computablePredEqEvalIdentity (hm : Computable m) (hm' : Computable m') (hβ : Computable β) (hV : Computable V)
    (hV' : Computable V') (hP : Computable P) : ComputablePred fun a => ∀ σ : DualCondition ℚ⟮β a⟯, ∀ p ∈ P a, ∃ p' ∈ P a,
      (∀ i j : Fin (m a), σ.1 (evalIdentity_2 (V a) i p.1) * evalIdentity_2 (V a) j p'.1 = σ.1 (evalIdentity_2 (V a) j p.1) * evalIdentity_2 (V a) i p'.1) ∧
      ∀ i j : Fin (m' a),
        σ.1 (evalIdentity_2 (V' a) i p.2) * evalIdentity_2 (V' a) j p'.2 = σ.1 (evalIdentity_2 (V' a) j p.2) * evalIdentity_2 (V' a) i p'.2 := by
  obtain ⟨I, hI, image⟩ := ComputableAlgebraicNumbers.AndIffRightOfImpDecideEqTrueEqTheory.algebraicNumbersIffRingAut ComputableAlgebraicNumbers.matrixIdentityAlgebraicNumbers
  have f {V : α → List (List AlgebraicNumbers)} (h : Computable V) : Computable fun a => (0 : AlgebraicNumbers) :: (V a).flatten :=
    logGtRec ((computableGtFlatMap_2 h .snd).of_eq fun _ => List.flatMap_id') (const 0)
  have Z := appendImpl_2 (f hV) (f hV')
  have π : Computable fun y : ((((α × List AlgebraicNumbers) × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => y.1.1.1.1.1 := computableGt (computableGt (computableGt (computableGt .fst)))
  have one {m : α → ℕ} {V : α → List (List AlgebraicNumbers)} (hm : Computable m) (hV : Computable V) {c : ℕ × ℕ → ℕ}
      (hc : Computable c) := computablePredGt_7 (computablePredGt_7 (computablePredIdentity
        (computableGtMul_2 (computableGtSubmoduleFrame (Z.comp π) (snd (computableGt (computableGt (computableGt .fst))))
          (computableGtEvalIdentity (hV.comp π) (snd .fst) (hc.comp (snd (computableGt (computableGt .fst))))))
          (computableGtEvalIdentity (hV.comp π) .snd (hc.comp (snd (computableGt .fst)))))
        (computableGtMul_2 (computableGtSubmoduleFrame (Z.comp π) (snd (computableGt (computableGt (computableGt .fst))))
          (computableGtEvalIdentity (hV.comp π) .snd (hc.comp (snd (computableGt (computableGt .fst))))))
          (computableGtEvalIdentity (hV.comp π) (snd .fst) (hc.comp (snd (computableGt .fst))))))
      (computableGtRange (hm.comp (computableGt (computableGt (computableGt .fst)))))) (computableGtRange (hm.comp (computableGt (computableGt .fst))))
  refine (computablePredGt_7 (computablePredGt_7 (algebraMapEqMatrixDependent (computablePredGt_2 (one hm hV .fst) (one hm' hV' .snd)) (hP.comp (computableGt .fst)))
    (hP.comp .fst)) (hI.comp (evalEqZero (logGtRec (const []) hβ) Z))).of_eq fun a => ?_
  have fix (γ : RingAut AlgebraicNumbers) (h : γ (β a) = β a) : ∀ x ∈ ℚ⟮β a⟯, γ x = x := fun x hx => by
    induction hx using adjoin_induction <;> simp_all
  have l (γ : RingAut AlgebraicNumbers) (i x) := submoduleFrameIdentity γ (List.mem_append_left (0 :: (V' a).flatten) (evalIdentityMemFlatten (V a) i x))
  have l' (γ : RingAut AlgebraicNumbers) (i x) := submoduleFrameIdentity γ (List.mem_append_right (0 :: (V a).flatten) (evalIdentityMemFlatten (V' a) i x))
  simp only [image, forall_exists_index, and_imp, List.forall_mem_singleton, ← rangeIff_5 (Equiv.refl (Fin _)),
    Equiv.refl_apply]
  refine ⟨fun h σ => ?_, ?_⟩
  · simpa only [l, l'] using h _ σ.1 (σ.2 _ (mem_adjoin_simple_self ℚ _)) rfl
  · rintro h _ γ o rfl
    simpa only [l, l'] using h ⟨γ, fix γ o⟩

theorem computablePredGtClassesTable_4 (hg : Computable g) (hk : Computable k) (hm : Computable m) (hm' : Computable m')
    (hq : Computable q) (hd : Computable d) (hβ : Computable β) (hV : Computable V) (hV' : Computable V')
    (hO : Computable O) (hO' : Computable O') : ComputablePred fun a =>
      (classesTable (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).SmoothHypersurfacesSubmoduleChart
        (classesTable (g a) (k a) (m' a) (C' a) (W' a) (ν' a) (V' a) (O' a) (F' a)) ℚ⟮β a⟯ (q a) (d a) := by
  classical
  have M := computableGt_10 hg hk
  have T := mul (mul (const 16) hk) M
  have n := computableGtRange_3 hg T
  have π : Computable fun x : α × List (ℕ × ℕ) => x.1 := .fst
  have τ : Computable fun x : ((α × List (ℕ × ℕ)) × ℕ × ℕ) × ℕ × ℕ => x.1.1.1 := computableGt (computableGt .fst)
  have Q : Computable fun x : α × List (ℕ × ℕ) => x.2.map Prod.swap := computableGt_12 .snd (evalEqZero (snd .snd) (computableGt .snd))
  have zero := algebraMapEqMatrixDependent (computablePredGt_2 (computablePredEqZero (hg.comp (computableGt .fst)) (T.comp (computableGt .fst)) (computableGt .snd))
    (computablePredEqZero (hg.comp (computableGt .fst)) (T.comp (computableGt .fst)) (snd .snd)))
    (Computable.snd (α := α) (β := List (ℕ × ℕ)))
  have c := (mul (mul (const 8) hk) M).comp τ
  have double := computablePredGt_7 (algebraMapEqMatrixDependent (computablePredGt_2
    (computablePredEqLift (hg.comp τ) (T.comp τ) (T.comp τ) (computableGt .snd) (computableGt (snd .fst)) (const 2) c)
    (computablePredEqLift (hg.comp τ) (T.comp τ) (T.comp τ) (snd .snd) (snd (snd .fst)) (const 2) c)) (snd .fst)) .snd
  refine (algebraMapEqMatrixDependent (computablePredGt_2 (computablePredGt_2 zero double) (computablePredGt_2
    (computablePredEqEvalIdentity (hm.comp π) (hm'.comp π) (hβ.comp π) (hV.comp π) (hV'.comp π) .snd) (computablePredGt_2
      (computablePredGt_2 (xIdentity_221 (hg.comp π) (T.comp π) (hq.comp π) .snd) (algebraicNumbersEqEvalIdentity_2 (hm.comp π)
        (hm'.comp π) (hd.comp π) (hV.comp π) (hV'.comp π) (hO.comp π) .snd))
      (computablePredGt_2 (xIdentity_221 (hg.comp π) (T.comp π) (hq.comp π) Q) (algebraicNumbersEqEvalIdentity_2 (hm'.comp π)
        (hm.comp π) (hd.comp π) (hV'.comp π) (hV.comp π) (hO'.comp π) Q)))))
    (computableGtSublists (computableGt_19 n n))).of_eq fun a => ?_
  dsimp only
  generalize hs : 16 * k a * denseInProof_2 (g a) (k a) = s
  generalize hL : List.range (s ^ g a * s ^ g a) ×ˢ List.range (s ^ g a * s ^ g a) = L
  subst hs
  have finiteIndexInProof_33 {m m' : ℕ} (C C' W W' V V' F F' ν ν' O O') {P : List (ℕ × ℕ)} (h : P ⊆ L) :=
    algebraicNumbersEqEvalIdentity (m := m) (m' := m') (q := q a) (d := d a) C C' W W' V V' F F' ν ν' O O' (hL ▸ h)
  have swap (P : List (ℕ × ℕ)) : Prod.swap ⁻¹' mvPolynomialLeCard (g a) (16 * k a * denseInProof_2 (g a) (k a)) P =
      mvPolynomialLeCard _ _ (P.map Prod.swap) := Set.ext fun p => by simp [mvPolynomialLeCard]
  have equivPerm {P : List (ℕ × ℕ)} (h : P ⊆ L) : P.map Prod.swap ⊆ L := fun _ m => by
    obtain ⟨p, o, rfl⟩ := List.mem_map.1 m
    have := h o
    rw [← hL, List.mem_product] at this ⊢
    exact this.symm
  refine .trans (exists_congr fun P => and_congr List.mem_sublists' Iff.rfl) ⟨fun ⟨P, h, ⟨z, t⟩, u, v, w⟩ => ?_, fun ⟨S, l⟩ => ?_⟩
  · have h := h.subset
    refine ⟨mvPolynomialLeCard _ _ P, ?_, ?_, fun σ => ?_, (finiteIndexInProof_33 _ _ _ _ _ _ _ _ _ _ _ _ h).2 v,
      swap P ▸ (finiteIndexInProof_33 _ _ _ _ _ _ _ _ _ _ _ _ (equivPerm h)).2 w⟩
    · simpa only [← iffNot (hL ▸ h), ← liftIdentity_7] using z
    · simpa only [← iffMemProductMemRange (hL ▸ h), ← iffNot (hL ▸ h), ← liftIdentity_7] using t
    · have := u σ
      simp only [← iffMemProductMemRange (hL ▸ h), ← iffNot (hL ▸ h)] at this
      exact this
  · obtain ⟨P, h, rfl⟩ : ∃ P : List (ℕ × ℕ), P.Sublist L ∧ mvPolynomialLeCard _ _ P = S :=
      ⟨L.filter fun x => ∃ p ∈ S, ((finFunctionFinEquivProdCongr _ _ p.1 : ℕ), (finFunctionFinEquivProdCongr _ _ p.2 : ℕ)) = x, List.filter_sublist,
        Set.ext fun p => by
          simp only [mvPolynomialLeCard, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, ← hL, List.mem_product, List.mem_range,
            Fin.is_lt, true_and, Prod.mk.injEq, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, ← Prod.ext_iff, exists_eq_right]⟩
    refine ⟨P, h, ⟨?_, ?_⟩, fun σ => ?_, (finiteIndexInProof_33 _ _ _ _ _ _ _ _ _ _ _ _ h.subset).1 l.forward,
      (finiteIndexInProof_33 _ _ _ _ _ _ _ _ _ _ _ _ (equivPerm h.subset)).1 (swap P ▸ l.backward)⟩
    · simpa only [← iffNot (hL ▸ h.subset), ← liftIdentity_7] using l.zero
    · simpa only [← iffMemProductMemRange (hL ▸ h.subset), ← iffNot (hL ▸ h.subset), ← liftIdentity_7] using l.double
    · simp only [← iffMemProductMemRange (hL ▸ h.subset), ← iffNot (hL ▸ h.subset)]
      exact l.intermediateFieldAlgebraicNumbers σ

end ExplicitAbelianVarieties
