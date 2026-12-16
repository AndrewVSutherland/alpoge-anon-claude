module
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core

section Evaluation
variable {γ ι : Type}

private theorem coeEvalEvalGt {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : k (polynomialAlgebraicNumbers c x P) = polynomialAlgebraicNumbers c (k ∘ x) P := by
  simp only [polynomialAlgebraicNumbers, coe_eval₂Hom]
  rw [hom_eval₂, show k.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  congr 1
  funext v
  cases v <;> simp

private theorem polynomialHomEvalGt {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : k (subInProof_4 c x Θ a) = subInProof_4 c (k ∘ x) (k Θ) a := by
  simp only [subInProof_4]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => coeEvalEvalGt k c x P

theorem mvPolynomialIdentity_216 {S : Type} [CommRing S] (c : γ → ℤ) (y : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (polynomialAlgebraicNumbers c (X : ι → MvPolynomial ι ℤ) P) = polynomialAlgebraicNumbers c y P := by
  have h := coeEvalEvalGt (aeval y : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom c X P
  have e : ((aeval y : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom ∘ X) = y := funext fun i => aeval_X y i
  rw [e] at h
  exact h

theorem mvPolynomialEqPderiv (c : γ → ℤ) (o : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv o (polynomialAlgebraicNumbers c (X : ι → MvPolynomial ι ℤ) P) = polynomialAlgebraicNumbers c X (pderiv (Sum.inr o) P) := by
  classical
  have hX : ∀ v : γ ⊕ ι, pderiv o (polynomialAlgebraicNumbers c (X : ι → MvPolynomial ι ℤ) (X v)) = polynomialAlgebraicNumbers c X (pderiv (Sum.inr o) (X v)) := by
    intro v
    cases v with
    | inl g => simp [polynomialAlgebraicNumbers, pderiv_X, Pi.single_apply]
    | inr i =>
      by_cases h : i = o
      · subst h; simp [polynomialAlgebraicNumbers, pderiv_X]
      · simp [polynomialAlgebraicNumbers, pderiv_X, Pi.single_apply, h]
  induction P using MvPolynomial.induction_on with
  | C a => simp [polynomialAlgebraicNumbers, pderiv_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP => rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hP, hX]

theorem mvPolynomialLeTotalDegree_13 (c : γ → ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (polynomialAlgebraicNumbers c (X : ι → MvPolynomial ι ℤ) P).totalDegree ≤ P.totalDegree := by
  classical
  have hg : ∀ v : γ ⊕ ι, (Sum.elim (fun g => ((c g : ℤ) : MvPolynomial ι ℤ)) X v).totalDegree ≤ 1 := by
    intro v
    cases v with
    | inl g => rw [Sum.elim_inl, ← eq_intCast C (c g), totalDegree_C]; exact zero_le_one
    | inr i => rw [Sum.elim_inr, totalDegree_X]
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [polynomialAlgebraicNumbers, coe_eval₂Hom, eval₂_monomial,
    show (Int.castRingHom (MvPolynomial ι ℤ)) (P.coeff m) = C (P.coeff m) from
      (eq_intCast _ _).trans (eq_intCast C _).symm]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans (le_totalDegree hm))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m v) (hg v))

end Evaluation

section Construction
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (c : γ → ℤ)

abbrev mvPolynomialInProof_299 : MvPolynomial (Fin s) ℤ := polynomialAlgebraicNumbers c X 𝓜.dl

abbrev AdjoinRootAlgebraMapCarrier : Type :=
  AdjoinRoot (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvPolynomialInProof_299 𝓜 c))).comp (polynomialAlgebraicNumbers c X)))

def adjoinRootAlgebraMap_3 (i : Fin s) : AdjoinRootAlgebraMapCarrier 𝓜 c :=
  AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvPolynomialInProof_299 𝓜 c)) (X i))

def adjoinRootIsLocalization (f : Φ) : AdjoinRootAlgebraMapCarrier 𝓜 c :=
  AdjoinRoot.of _ (IsLocalization.Away.invSelf (mvPolynomialInProof_299 𝓜 c)) * subInProof_4 c (adjoinRootAlgebraMap_3 𝓜 c) (AdjoinRoot.root _) (𝓜.el f)

theorem adjoinRootIdentity_7 (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    polynomialAlgebraicNumbers c (adjoinRootAlgebraMap_3 𝓜 c) P =
      AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvPolynomialInProof_299 𝓜 c)) (polynomialAlgebraicNumbers c X P)) :=
  (coeEvalEvalGt ((AdjoinRoot.of _).comp (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvPolynomialInProof_299 𝓜 c)))) c X P).symm

theorem adjoinRootEqZero : subInProof_4 c (adjoinRootAlgebraMap_3 𝓜 c) (AdjoinRoot.root _) 𝓜.W = 0 := by
  have e : polynomialAlgebraicNumbers c (adjoinRootAlgebraMap_3 𝓜 c) = (AdjoinRoot.of _).comp
      ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvPolynomialInProof_299 𝓜 c))).comp (polynomialAlgebraicNumbers c X)) :=
    RingHom.ext fun P => adjoinRootIdentity_7 𝓜 c P
  rw [subInProof_4, e, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

theorem isUnitInProof_58 : IsUnit (polynomialAlgebraicNumbers c (adjoinRootAlgebraMap_3 𝓜 c) 𝓜.dl) := by
  rw [adjoinRootIdentity_7]
  exact (IsLocalization.Away.algebraMap_isUnit _).map _

theorem mulEqAdjoinRoot (f : Φ) :
    polynomialAlgebraicNumbers c (adjoinRootAlgebraMap_3 𝓜 c) 𝓜.dl * adjoinRootIsLocalization 𝓜 c f = subInProof_4 c (adjoinRootAlgebraMap_3 𝓜 c) (AdjoinRoot.root _) (𝓜.el f) := by
  rw [adjoinRootIdentity_7, adjoinRootIsLocalization, ← mul_assoc, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, one_mul]

def univSup_13 [Fintype Φ] [Fintype B] : ℕ :=
  1 + Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
    Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
      (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)

theorem adjoinRootEqNatDegree (hW : 𝓜.W.Monic) (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    polynomialAlgebraicNumbers c (adjoinRootAlgebraMap_3 𝓜 c) 𝓜.dl * adjoinRootIsLocalization 𝓜 c x * AdjoinRoot.root _ ^ (a : ℕ) =
      ∑ b : Fin (𝓜.W.natDegree + 1), polynomialAlgebraicNumbers c (adjoinRootAlgebraMap_3 𝓜 c) (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)) *
        AdjoinRoot.root _ ^ (b : ℕ) := by
  rw [mulEqAdjoinRoot]
  have hr := Polynomial.modByMonic_add_div (𝓜.el x * Polynomial.X ^ (a : ℕ)) 𝓜.W
  have h1 : subInProof_4 c (adjoinRootAlgebraMap_3 𝓜 c) (AdjoinRoot.root _) (𝓜.el x) * AdjoinRoot.root _ ^ (a : ℕ) =
      subInProof_4 c (adjoinRootAlgebraMap_3 𝓜 c) (AdjoinRoot.root _) ((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W) := by
    have e := congrArg (subInProof_4 c (adjoinRootAlgebraMap_3 𝓜 c) (AdjoinRoot.root _)) hr
    have hPolynomialGtAlgebraMap : Polynomial.eval₂ (polynomialAlgebraicNumbers c (adjoinRootAlgebraMap_3 𝓜 c)) (AdjoinRoot.root _) 𝓜.W = 0 := adjoinRootEqZero 𝓜 c
    simp only [subInProof_4, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, hPolynomialGtAlgebraMap, zero_mul,
      add_zero] at e ⊢
    exact e.symm
  rw [h1, subInProof_4, Polynomial.eval₂_eq_sum_range' _
    (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hW)), ← Fin.sum_univ_eq_sum_range]

theorem mulIdentity_781 {A : Type} [CommRing A] (mulIdentity_1578 φp a a' b b' w u u' : A) (hph : mulIdentity_1578 * a * u' = -(φp * b * u))
    (ha : a * a' = 1) (hb : b * b' = 1) : mulIdentity_1578 * (b' * w) * u' = -(φp * (a' * w) * u) := by
  linear_combination (a' * b' * w) * hph - (mulIdentity_1578 * b' * w * u') * ha - (φp * a' * w * u) * hb

end Construction

theorem univSupUnfold : ModelNatDegreeCondition := by
  intro γ Φ B _ _ _ s 𝓜
  classical
  refine ⟨univSup_13 𝓜, by unfold univSup_13; omega, fun c hc => ?_⟩
  obtain ⟨-, hinv, oneLeExpExp, hHstepAdjoinRoot, hstepImpl⟩ := hc (AdjoinRootAlgebraMapCarrier 𝓜 c) (adjoinRootAlgebraMap_3 𝓜 c) (AdjoinRoot.root _) (adjoinRootIsLocalization 𝓜 c)
    (isUnitInProof_58 𝓜 c) (adjoinRootEqZero 𝓜 c) (mulEqAdjoinRoot 𝓜 c)
  have hT : (fun i => adjoinRootIsLocalization 𝓜 c (𝓜.fr 𝓜.root i)) = adjoinRootAlgebraMap_3 𝓜 c := funext oneLeExpExp
  have hArgIdentity_3 : ∀ β, 𝓜.arg (adjoinRootIsLocalization 𝓜 c) β =
      fun o : Option (Fin s) => adjoinRootIsLocalization 𝓜 c (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)) :=
    fun β => funext fun o => by cases o <;> rfl
  have hbdImpl : Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
      Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
        (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree) < univSup_13 𝓜 := by
    unfold univSup_13; omega
  letI : Algebra ℤ (AdjoinRootAlgebraMapCarrier 𝓜 c) := Ring.toIntAlgebra _
  refine ⟨AdjoinRootAlgebraMapCarrier 𝓜 c, inferInstance,
    { gen := adjoinRootIsLocalization 𝓜 c
      fr := 𝓜.fr
      fr' := fun β i => 𝓜.inv (𝓜.fr β i)
      inv := fun β i => (hinv (𝓜.fr β i)).1
      root := 𝓜.root
      par := 𝓜.par
      rk := 𝓜.rk
      pos := 𝓜.pos
      finrankBound_2 := 𝓜.finrankBound_2
      finiteDimensionalLePow := 𝓜.finiteDimensionalLePow
      step := 𝓜.step
      P := fun β => polynomialAlgebraicNumbers c X (𝓜.P β)
      u := 𝓜.u
      u' := 𝓜.u'
      deg := fun β => lt_of_le_of_lt (mvPolynomialLeTotalDegree_13 c _)
        (lt_of_le_of_lt (Finset.le_sup (f := fun β => (𝓜.P β).totalDegree) (Finset.mem_univ β)) (by omega))
      rel := fun β hβ => by
        obtain ⟨h1, h2, h3, -⟩ := hstepImpl β hβ
        rw [hArgIdentity_3] at h1 h2 h3
        refine ⟨?_, ?_, ?_⟩
        · rw [mvPolynomialIdentity_216]; exact h1
        · rw [mvPolynomialEqPderiv, mvPolynomialIdentity_216]; exact h2
        · rw [mvPolynomialEqPderiv, mvPolynomialIdentity_216]; exact h3
      jac := fun β => adjoinRootIsLocalization 𝓜 c (𝓜.primrecGtUnpair_2 β) * ∏ i, adjoinRootIsLocalization 𝓜 c (𝓜.inv (𝓜.fr β i))
      genEqOne := by
        show adjoinRootIsLocalization 𝓜 c (𝓜.primrecGtUnpair_2 𝓜.root) * ∏ i, adjoinRootIsLocalization 𝓜 c (𝓜.inv (𝓜.fr 𝓜.root i)) = 1
        rw [hHstepAdjoinRoot, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => by rw [← oneLeExpExp i]; exact (hinv _).1
      genIdentity_5 := fun β hβ => by
        obtain ⟨-, -, -, hph⟩ := hstepImpl β hβ
        have hE : ∏ i ∈ Finset.univ.erase (𝓜.pos β), adjoinRootIsLocalization 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)) =
            ∏ i ∈ Finset.univ.erase (𝓜.pos β), adjoinRootIsLocalization 𝓜 c (𝓜.inv (𝓜.fr β i)) :=
          Finset.prod_congr rfl fun i hi => by rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
        show adjoinRootIsLocalization 𝓜 c (𝓜.primrecGtUnpair_2 β) * (∏ i, adjoinRootIsLocalization 𝓜 c (𝓜.inv (𝓜.fr β i))) * adjoinRootIsLocalization 𝓜 c (𝓜.u' β) =
          -(adjoinRootIsLocalization 𝓜 c (𝓜.primrecGtUnpair_2 (𝓜.par β)) * (∏ i, adjoinRootIsLocalization 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i))) * adjoinRootIsLocalization 𝓜 c (𝓜.u β))
        rw [← Finset.mul_prod_erase Finset.univ (fun i => adjoinRootIsLocalization 𝓜 c (𝓜.inv (𝓜.fr β i))) (Finset.mem_univ (𝓜.pos β)),
          ← Finset.mul_prod_erase Finset.univ (fun i => adjoinRootIsLocalization 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)))
            (Finset.mem_univ (𝓜.pos β)), hE]
        exact mulIdentity_781 _ _ _ _ _ _ _ _ _ hph (hinv _).1 (hinv _).1
      δ := mvPolynomialInProof_299 𝓜 c
      ω := fun a => AdjoinRoot.root _ ^ (a : ℕ)
      hOneIdentity_2 := by simp
      hIsUnitLeG := ⟨by rw [hT, mvPolynomialIdentity_216]; exact isUnitInProof_58 𝓜 c,
        (mvPolynomialLeTotalDegree_13 c _).trans (by omega)⟩
      table := fun x a => ⟨fun b => polynomialAlgebraicNumbers c X (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)),
        fun b => (mvPolynomialLeTotalDegree_13 c _).trans ((Finset.le_sup
          (f := fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
            (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)
          (Finset.mem_univ (x, a, b))).trans (by omega)),
        by rw [hT]; simp only [mvPolynomialInProof_299, mvPolynomialIdentity_216]; exact adjoinRootEqNatDegree 𝓜 c 𝓜.monic.1 x a⟩ },
    fun β i => rfl, rfl, fun β => ?_, fun p _ n S _ T Θ hdl hPolynomialGtAlgebraMap => ?_⟩
  · show (adjoinRootIsLocalization 𝓜 c (𝓜.primrecGtUnpair_2 β) * ∏ i, adjoinRootIsLocalization 𝓜 c (𝓜.inv (𝓜.fr β i))) * ∏ i, adjoinRootIsLocalization 𝓜 c (𝓜.fr β i) =
      adjoinRootIsLocalization 𝓜 c (𝓜.primrecGtUnpair_2 β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => by rw [mul_comm]; exact (hinv _).1, mul_one]
  · have e : (⇑(eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) ∘ (X : Fin s → MvPolynomial (Fin s) ℤ)) = T :=
      funext fun i => by rw [Function.comp_apply, eval₂Hom_X']
    have hφ : ∀ P, eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (polynomialAlgebraicNumbers c X P) = polynomialAlgebraicNumbers c T P := fun P =>
      (coeEvalEvalGt (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) c X P).trans (congrArg (fun y => polynomialAlgebraicNumbers c y P) e)
    have hu : IsUnit (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (mvPolynomialInProof_299 𝓜 c)) := by
      rw [mvPolynomialInProof_299, hφ]; exact hdl
    obtain ⟨mvPolynomialAeval_74, hφ1⟩ : ∃ mvPolynomialAeval_74 : Localization.Away (mvPolynomialInProof_299 𝓜 c) →+* TruncatedWittVector p n S,
        ∀ P, mvPolynomialAeval_74 (algebraMap _ _ P) = eval₂Hom (Int.castRingHom _) T P :=
      ⟨IsLocalization.Away.lift (S := Localization.Away (mvPolynomialInProof_299 𝓜 c)) (mvPolynomialInProof_299 𝓜 c) hu,
        fun P => IsLocalization.Away.lift_eq (mvPolynomialInProof_299 𝓜 c) hu P⟩
    have hAlgebraMapMvPolynomial : (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvPolynomialInProof_299 𝓜 c))).comp
        (polynomialAlgebraicNumbers c X))).eval₂ mvPolynomialAeval_74 Θ = 0 := by
      rw [Polynomial.eval₂_map,
        show mvPolynomialAeval_74.comp ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvPolynomialInProof_299 𝓜 c))).comp (polynomialAlgebraicNumbers c X)) =
          polynomialAlgebraicNumbers c T from RingHom.ext fun P => by simp only [RingHom.comp_apply, hφ1, hφ]]
      exact hPolynomialGtAlgebraMap
    obtain ⟨χ, hχ, hAdjoinRootEqCoeff⟩ : ∃ χ : AdjoinRootAlgebraMapCarrier 𝓜 c →+* TruncatedWittVector p n S,
        (∀ a, χ (AdjoinRoot.of _ a) = mvPolynomialAeval_74 a) ∧ χ (AdjoinRoot.root _) = Θ :=
      ⟨AdjoinRoot.lift mvPolynomialAeval_74 Θ hAlgebraMapMvPolynomial, fun a => AdjoinRoot.lift_of _, AdjoinRoot.lift_root _⟩
    have hNormIdentity_6 : χ ∘ adjoinRootAlgebraMap_3 𝓜 c = T := funext fun i => by
      simp only [Function.comp_apply, adjoinRootAlgebraMap_3, hχ, hφ1, eval₂Hom_X']
    refine ⟨χ, fun i => ?_, fun f => ?_⟩
    · show χ (adjoinRootIsLocalization 𝓜 c (𝓜.fr 𝓜.root i)) = T i
      rw [oneLeExpExp i]; exact congrFun hNormIdentity_6 i
    · show polynomialAlgebraicNumbers c T 𝓜.dl * χ (adjoinRootIsLocalization 𝓜 c f) = subInProof_4 c T Θ (𝓜.el f)
      rw [← hNormIdentity_6, ← hAdjoinRootEqCoeff, ← coeEvalEvalGt, ← polynomialHomEvalGt, ← map_mul, mulEqAdjoinRoot]

end Arithmetic.WittVectorMethod.BlowupSubstitution
