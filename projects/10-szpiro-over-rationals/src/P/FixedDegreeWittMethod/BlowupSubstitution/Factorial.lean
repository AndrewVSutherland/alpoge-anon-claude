module
public import P.FixedDegreeWittMethod.BlowupSubstitution.UnivSup
public import P.FixedDegreeWittMethod.BlowupSubstitution.LogPowBound
public import P.FixedDegreeWittMethod.BlowupSubstitution.Bounded

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.ArithmeticCondition_3.NatDegreeXLeCoreTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.BlowupSubstitution

section Evaluation
variable {γ ι : Type}

theorem coeEvalEvalGt {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : k (polynomialAlgebraicNumbers c x P) = polynomialAlgebraicNumbers c (k ∘ x) P := by
  simp only [polynomialAlgebraicNumbers, coe_eval₂Hom]
  rw [hom_eval₂, show k.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  congr 1
  funext v
  cases v <;> simp

theorem polynomialHomEvalGt {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : k (subInProof_4 c x Θ a) = subInProof_4 c (k ∘ x) (k Θ) a := by
  simp only [subInProof_4]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => coeEvalEvalGt k c x P

end Evaluation

theorem coeffLeAdd_5 {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic) {b : ℕ}
    (hb : ∀ k, (W.coeff k).totalDegree ≤ b) (n : ℕ) : ∀ (F : Polynomial (MvPolynomial σ ℤ)) (d : ℕ),
      (∀ k, n ≤ k → F.coeff k = 0) → (∀ k, (F.coeff k).totalDegree ≤ d) →
      ∀ k, ((F %ₘ W).coeff k).totalDegree ≤ d + n * b := by
  induction n with
  | zero =>
    intro F d hF _ k
    have zero : F = 0 := Polynomial.ext fun j => hF j (Nat.zero_le j)
    simp [zero]
  | succ n ih =>
    intro F d hF hd k
    by_cases hn : n < W.natDegree
    · rw [(Polynomial.modByMonic_eq_self_iff hW).2]
      · exact (hd k).trans (Nat.le_add_right _ _)
      · rw [Polynomial.degree_eq_natDegree hW.ne_zero]
        exact (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun j hj => hF j (by omega)
    have coeff : ∀ j, (F - W * (Polynomial.C (F.coeff n) * Polynomial.X ^ (n - W.natDegree))).coeff j = F.coeff j -
        if n - W.natDegree ≤ j then W.coeff (j - (n - W.natDegree)) * F.coeff n else 0 := fun j => by
      rw [Polynomial.coeff_sub, ← mul_assoc, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]
    have statement_eq_proof_type : F %ₘ W = (F - W * (Polynomial.C (F.coeff n) * Polynomial.X ^ (n - W.natDegree))) %ₘ W := by
      rw [Polynomial.sub_modByMonic, Polynomial.self_mul_modByMonic hW, sub_zero]
    rw [statement_eq_proof_type]
    refine (ih _ (d + b) (fun j hj => ?_) (fun j => ?_) k).trans (le_of_eq (by ring))
    · rw [coeff, if_pos (by omega)]
      rcases hj.eq_or_lt with rfl | hj
      · rw [show n - (n - W.natDegree) = W.natDegree by omega, hW.coeff_natDegree, one_mul, sub_self]
      · rw [hF j hj, Polynomial.coeff_eq_zero_of_natDegree_lt (p := W) (by omega), zero_mul, sub_zero]
    · rw [coeff]
      refine (totalDegree_sub _ _).trans (max_le ((hd j).trans (Nat.le_add_right _ _)) ?_)
      split_ifs
      · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hb _) (hd n)).trans (add_comm b d).le)
      · simp

def factorialInProof_33 (b : ℕ) : ℕ := 1 + b + b + (b + (2 * b + 1) * b)

variable {γ Φ B : Type} [Fintype Φ] [Fintype B] {s : ℕ}

theorem factorialBound_32 {𝓜 : ModelInProof γ s Φ B} {b : ℕ} (h : CardBoundedDegreeCondition b 𝓜) :
    univSup_13 𝓜 ≤ factorialInProof_33 b := by
  obtain ⟨hdl, hW, hOneIdentity_13, -, hP⟩ := h
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Finset.sup_le fun β _ => (hP β).1) 1) hdl.1)
    (Finset.sup_le fun t _ => coeffLeAdd_5 𝓜.monic.1 (fun k => (hW.2 k).1) _ _ _
      (fun k hk => ?_) (fun k => ?_) _)
  · have ha := t.2.1.2
    have hd := (hOneIdentity_13 t.1).1
    have hρ := hW.1
    rw [Polynomial.coeff_mul_X_pow', if_pos (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact ((hOneIdentity_13 t.1).2 _).1
    · simp

theorem truncatedWittVectorIdentity (𝓜 : ModelInProof γ s Φ B) {g : ℕ} (hg : univSup_13 𝓜 ≤ g) (c : γ → ℤ) (hc : 𝓜.ValuationConditionConjCondition c) :
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (M : GenFrRootJacData ℤ 𝒜 s g 𝓜.W.natDegree Φ B),
      (∀ β i, M.fr β i = 𝓜.fr β i) ∧ M.root = 𝓜.root ∧ (∀ β, M.existsMatrixTrace β = M.gen (𝓜.primrecGtUnpair_2 β)) ∧
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p n S)
        (Θ : TruncatedWittVector p n S), IsUnit (polynomialAlgebraicNumbers c T 𝓜.dl) → subInProof_4 c T Θ 𝓜.W = 0 →
        ∃ χ : 𝒜 →+* TruncatedWittVector p n S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
          ∀ f, polynomialAlgebraicNumbers c T 𝓜.dl * χ (M.gen f) = subInProof_4 c T Θ (𝓜.el f) := by
  classical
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

theorem subfieldNeSubmoduleDep (hLF : ∀ (p : ℕ) [Fact p.Prime], WittVectorCardCondition p (ResidueGeometry.PrimeFieldClosure p)) (𝓜 : ModelInProof γ s Φ B) (hs : 0 < s)
    {g c' : ℕ} (hg : univSup_13 𝓜 ≤ g) (hc' : 1 ≤ c')
    (hcountImpl : 100 * Fintype.card B * ((𝓜.W.natDegree + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c') {l A : ℕ}
    (𝒜 : algIcc γ Φ B s A)
    (hA : RenameInlCondition 𝓜 l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') (27 * g * s ^ 2 * (4 * c')) 𝒜) (κ : γ → ℤ)
    (hκ : 𝓜.ValuationConditionConjCondition κ) (p : ℕ) [Fact p.Prime] (hp : 2 * 2 ^ l ≤ p) (hLamMembership : A < p) :
    ∃ (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin s => 2 ^ l + 1)
      (R : icc_4 B s A → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
      Q₀ ≠ 0 ∧ Q₀ ∈ submoduleDep p _ _ 1 (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      ∀ f, R f ∈ submoduleDep p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
        R f ∈ submoduleDep p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
        𝒜.SubfieldWittVectorCondition κ p (2 ^ l + 1) f Q₀ (R f) := by
  obtain ⟨𝒜', _, M, hfr, oneLeExpExp, hGenIdentity, hχ⟩ := truncatedWittVectorIdentity 𝓜 hg κ hκ
  have : DecidableEq B := Classical.decEq B
  obtain ⟨Q, hAevalGtElim, hDegreeEqWithBot, hSupportMatrixEqBy⟩ := hLF p ℤ 𝒜' Φ B s g 𝓜.W.natDegree l c' M (Int.castRingHom _) hs hp
    hcountImpl
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ 2 ^ l := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have key : ∀ f : icc_4 B s A, ∃ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1,
      R ∈ submoduleDep p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      R ∈ submoduleDep p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      𝒜.SubfieldWittVectorCondition κ p (2 ^ l + 1) f Q R := by
    intro f
    have hlocal : M.MvPolynomialElimCondition p (ResidueGeometry.PrimeFieldClosure p) (Int.castRingHom _) l (2 ^ l)
        (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q f.1 f.addSubmonoidIffCoeff
        f.inlEqOne (f.minNatAbsInProof l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) := by
      by_cases hk : f.2.1 = 0
      · have hWittVectorIdentity_2 : f.inlEqOne = 0 := by simp [icc_4.inlEqOne, hk]
        by_cases he : f.addSubmonoidIffCoeff = 0
        · have hN : f.minNatAbsInProof l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') = 0 := by
            simp [icc_4.minNatAbsInProof, hk,      he]
          rw [hWittVectorIdentity_2, hN, zero_mul, he]
          exact (hSupportMatrixEqBy f.1).1
        · have hN : f.minNatAbsInProof l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') =
              min (l + 4 * c' + ∑ i,        (f.addSubmonoidIffCoeff i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') := by
            simp [icc_4.minNatAbsInProof, hk,      he]
          rw [hWittVectorIdentity_2, hN]
          refine (hSupportMatrixEqBy f.1).2.1 f.addSubmonoidIffCoeff ?_
          obtain ⟨i, hi⟩ := Function.ne_iff.1 he
          refine ⟨i, fun hdvd => hi (Int.eq_zero_of_abs_lt_dvd hdvd ?_)⟩
          have hb := (f.2.2 i).2
          have hA' : (A : ℤ) < p := by      exact_mod_cast hLamMembership
          rw [abs_lt]
          simp only [icc_4.addSubmonoidIffCoeff]
          constructor <;> linarith [hb.1,   hb.2]
      · have hWittVectorIdentity_2 : f.inlEqOne = 1 := by simp [icc_4.inlEqOne, hk]
        have hN : f.minNatAbsInProof l (4 * c') (2   ^ l * s * (l + 4 * c') + 4 * c') = 2 ^ l * s * (l + 4 * c') + 4 * c' := by
          simp [icc_4.minNatAbsInProof, hk]
        rw [hWittVectorIdentity_2, hN]
        exact (hSupportMatrixEqBy f.1).2.2 f.addSubmonoidIffCoeff
    obtain ⟨R, h1, h2, h3⟩ := rMemSubmoduleDep_3 𝓜 𝒜 hA κ hκ p M hfr oneLeExpExp hGenIdentity (hχ p (2 ^ l + 1)) Q f _ hlocal
    refine ⟨R, ?_, ?_, h3⟩
    · convert h1 using 2
      rw [eq_div_iff hpmImpl.ne']
      push_cast
      ring
    · convert h2 using 2
      rw [eq_div_iff hpmImpl.ne']
      push_cast
      ring
  choose R hR using key
  refine ⟨Q, R, hAevalGtElim, ?_, hR⟩
  refine depIffSupport.2 fun e he => (depIffSupport.1 hDegreeEqWithBot e he).trans (Nat.cast_le.2 ?_)
  have h1 : s * (l + 4 * c' + 1) ≤ 2 * (s * (l + 4 * c')) := by nlinarith
  have h2 : s * (l + 4 * c') ≤ 2 ^ l * s * (l + 4 * c') := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  linarith

end Arithmetic.WittVectorMethod.ArithmeticCondition_3.NatDegreeXLeCoreTheory
