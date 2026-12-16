import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.Subfield3
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.ElimInr2
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.CoeffMemSubmoduleDep
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.SupportLtMonomial
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.PMemSubmodule2
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

section chart
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem qEqSuccPos (m N G : ℕ) {s γ : ℝ} (hG : (G : ℝ) ≤ s)
    {Q : idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ submoduleInProof_130 p K m N s) (hγ : Q ∈ submoduleDep p _ K 1 γ) :
    ∃ Q' : idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1,
      Q = X ⟨(0, 0), Nat.succ_pos m⟩ ^ (p ^ m * G) * Q' ∧ Q' ∈ submoduleDep p _ K 1 (γ - G) := by
  classical
  set v₀ : elimInr fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩
  set s₀ : ProjectiveVarietiesCondition fun _ : Fin (N + 1) => m + 1 := Finsupp.single v₀ (p ^ m * G)
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hle : ∀ a ∈ Q.support, s₀ ≤ a := by
    intro a ha
    have h1 : s ≤ (a v₀ : ℝ) / (p : ℝ) ^ m := ((mem_restrictSupport_iff K).1 hQ) ha
    intro v
    by_cases hvImpl : v = v₀
    · subst hvImpl
      simp only [s₀, Finsupp.single_eq_same]
      have h2 : ((p ^ m * G : ℕ) : ℝ) ≤ a v₀ := by
        push_cast
        rw [le_div_iff₀ hpmImpl] at h1
        nlinarith
      exact_mod_cast h2
    · simp only [s₀]
      rw [Finsupp.single_apply, if_neg (fun h => hvImpl h.symm)]
      exact Nat.zero_le _
  have starRingEndInProof_7 : asIdealEqP p 1 s₀ = G := by
    simp only [s₀, asIdealEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, natDegreeBound]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    push_cast
    field_simp
    ring
  refine ⟨∑ a ∈ Q.support, monomial (a - s₀) (Q.coeff a), ?_, ?_⟩
  · rw [X_pow_eq_monomial, Finset.mul_sum]
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [monomial_mul, one_mul, add_tsub_cancel_of_le (hle a ha)]
  · rw [depIffSupport]
    intro b hb
    obtain ⟨a, ha, hba⟩ : ∃ a ∈ Q.support, b = a - s₀ := by
      have := Finset.mem_of_subset (support_sum) hb
      simp only [Finset.mem_biUnion] at this
      obtain ⟨a, ha, hb'⟩ := this
      exact ⟨a, ha, Finset.mem_singleton.1 (support_monomial_subset hb')⟩
    have hsum : a = b + s₀ := by rw [hba, tsub_add_cancel_of_le (hle a ha)]
    have := (depIffSupport.1 hγ) a ha
    rw [hsum, mLeAdd, starRingEndInProof_7] at this
    linarith
end chart


section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem submoduleDepBound {a b : ℝ} (h : a ≤ b) : submoduleDep p dep K 1 a ≤ submoduleDep p dep K 1 b :=
  fun _ hQ => depIffSupport.2 fun c hc => (depIffSupport.1 hQ c hc).trans h

private theorem submoduleDepBound_10 (a b : ℝ) : submoduleDep p dep K 1 a * submoduleDep p dep K 1 b ≤ submoduleDep p dep K 1 (a +
    b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mulMemDep hx hy

private theorem submoduleBound_38 (v : idealMvPowerSeries K dep) (J : Submodule K (idealMvPowerSeries K dep)) {D D' : ℝ} (h : D ≤
    D') :
    Submodule.span K {v} * submoduleDep p dep K 1 D ⊔ J * submoduleDep p dep K 1 D ≤
      Submodule.span K {v} * submoduleDep p dep K 1 D' ⊔ J * submoduleDep p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (submoduleDepBound p h)) (mul_le_mul' le_rfl (submoduleDepBound p h))

omit [Fact p.Prime] in
private theorem grpOverEqElimInr_2 (m : ℕ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) = X (elimInr_16 m l) ^ p ^ m := by
  rw [grpOver, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem depMembership_4 (m : ℕ) (l : ι) : grpOver p (fun _ : ι => m + 1) K (X
    l) ∈ submoduleDep p _ K 1 1 := by
  rw [grpOverEqElimInr_2, X_pow_eq_monomial, depIffSupport]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqOne]
end sub

section num
private theorem addBound_365 (N q d t : ℕ) :
    (kappa5 N t + 1) * (kappa14 N q d t + 1) + (kappa20 N q t + 1) * kappa12 N q d t * (1 + kappa20 N q t *
        kappa15 N q t) +
      kappa12 N q d t ≤ arithmeticRoth_15 N q d t := by
  unfold arithmeticRoth_15
  have hr : kappa5 N t + 1 ≤ kappa12 N q d t := by
    unfold kappa12
    nlinarith [Nat.zero_le ((4 * kappa10 N q t + 3) * (kappa10 N q t + 1) * (kappa5 N t + 1)), Nat.zero_le
        (kappa10
        N q t)]
  set T := kappa12 N q d t
  set morSubalgebraEndGt := kappa14 N q d t
  set valuationLtIsAlgebraic := kappa15 N q t
  set x := kappa20 N q t
  set e := kappa13 N q d t
  set B := T * (e + 1) + morSubalgebraEndGt + valuationLtIsAlgebraic + x + 4 with hB
  have hTB : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : valuationLtIsAlgebraic + 1 ≤ B := by omega
  have hdB : morSubalgebraEndGt + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have frameInProof_3 : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (kappa5 N t + 1) * (morSubalgebraEndGt + 1) ≤ B ^ 3 * (morSubalgebraEndGt + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans hTB).trans frameInProof_3)
  have h2 : (x + 1) * T * (1 + x * valuationLtIsAlgebraic) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * valuationLtIsAlgebraic ≤ (x + 1) * (valuationLtIsAlgebraic + 1) := by nlinarith
    have e2 : T * ((x + 1) * (valuationLtIsAlgebraic + 1)) ≤ B * (B * B) := Nat.mul_le_mul hTB (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * valuationLtIsAlgebraic) ≤ (x + 1) * (T * ((x + 1) * (valuationLtIsAlgebraic + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := hTB.trans frameInProof_3
  calc (kappa5 N t + 1) * (morSubalgebraEndGt + 1) + (x + 1) * T * (1 + x * valuationLtIsAlgebraic) + T
      ≤ B ^ 3 * (morSubalgebraEndGt + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (morSubalgebraEndGt + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ hdB
    _ = B ^ 4 := by ring

private theorem unfoldLeTransLe_2 (N q d t u : ℕ) : kappa14 N q d t ≤ kappa22 N q d t u := by
  unfold kappa22
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem oneBound_92 (N q d t u : ℕ) : 1 ≤ kappa22 N q d t u := by
  unfold kappa22
  exact Nat.one_le_pow _ _ (by omega)

private theorem unfoldSumLeSumLe (N q t : ℕ) (g : InrCarrier_2 N q (kappa5 N t)) : arithmeticRoth_7 N q t g ≤ kappa15 N
    q t := by
  unfold arithmeticRoth_7 kappa15
  have h : (∑ i, (g.2 i : ℕ)) ≤ N * kappa5 N t := by
    calc (∑ i, (g.2 i : ℕ)) ≤ ∑ _i : Fin N, kappa5 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * kappa5 N t := by simp
  calc kappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - kappa8 N q ≤ kappa9 N q t * ((∑ i, (g.2 i : ℕ)) -
         1) := Nat.sub_le _ _
    _ ≤ kappa9 N q t * (N * kappa5 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h)
    _ = kappa9 N q t * N * kappa5 N t := by ring
end num


section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem grpOverMemSubmodule_7 :
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.existsMatrixTrace,
            i)) -
            grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.maxLeRange, i)) *
              ∏ g : InrCarrier_2 N q (kappa5 N t), grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.u g,
                  i)) ^ arithmeticRoth_7 N q t g ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) := by
  have h := elimInrHsupp N q d t u p R σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (.inr (.inr (.inl
      1))) i (oneBound_92 N q d t u)
  convert h using 1
  simp [mvPolynomialInProof_40, mvPolynomialInProof_65, map_sub, map_mul, map_prod, map_pow]

private theorem grpOverMemSubmodule_9 :
    (∑ g : InrCarrier_2 N q (kappa5 N t), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
        (ResidueGeometry.PrimeFieldClosure p)
        (X (InrCarrierCarrier.A g, i)) * ∏ g' ∈ Finset.univ.erase g, grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.u g',
            i)) ^ arithmeticRoth_7 N q t g') -
        C ((M : ResidueGeometry.PrimeFieldClosure p) ^ kappa15 N q t) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) := by
  have h := elimInrHsupp N q d t u p R σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (oneBound_92 N q d t u)
  convert h using 1
  simp [mvPolynomialInProof_40, mvPolynomialInProof_65, mvPolynomialInProof_131, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem powMemSubmodule_7 (J : Submodule K (idealMvPowerSeries K dep)) {φ' ψ' V : idealMvPowerSeries K dep} {S D :
    ℝ} (T : ℕ) (hS : 0 ≤ S)
    (isBalancedLocallyOfFiniteType_2 : 0 ≤ D) (hφ : φ' ∈ submoduleDep p dep K 1 1) (hψ : ψ' ∈ submoduleDep p dep K 1 1) (hV : V ∈ submoduleDep p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : idealMvPowerSeries K dep}
    (hZImpl : Z ∈ Submodule.span K {V ^ T} * submoduleDep p dep K 1 D ⊔ J * submoduleDep p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * submoduleDep p dep K 1 (D + T * (1 + S)) ⊔
      J * submoduleDep p dep K 1 (D + T * (1 + S)) := by
  have hT0Impl : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have hZModIdentity_13 : ψ' ^ T ∈ submoduleDep p dep K 1 T := by simpa using powMemDep hψ T
  have hgeom : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ submoduleDep p dep K 1 (T * (1 +
      S)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < T := Finset.mem_range.1 hj
    have h1 := mulMemDep (powMemDep hφ j) (powMemDep (mulMemDep hψ hV) (T - 1 - j))
    refine submoduleDepBound p ?_ h1
    have hjT : (j : ℝ) + ((T - 1 - j : ℕ) : ℝ) ≤ T := by
      have : j + (T - 1 - j) ≤ T := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((T - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : φ' ^ T - (ψ' * V) ^ T ∈ J * submoduleDep p dep K 1 (T * (1 + S)) := by
    rw [(geom_sum₂_mul φ' (ψ' * V) T).symm.trans (mul_comm _ _)]
    exact Submodule.mul_mem_mul hrel hgeom
  have hspanImpl : Submodule.span K {(ψ' * V) ^ T} ≤
      Submodule.span K {φ' ^ T} ⊔ J * submoduleDep p dep K 1 (T * (1 + S)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : (ψ' * V) ^ T = φ' ^ T - (φ' ^ T - (ψ' * V) ^ T) := by ring
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right hdiff)
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K {V ^ T} * submoduleDep p dep K 1 D ⊔ J * submoduleDep p
      dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * submoduleDep p dep K 1 (D + T * (1 + S)) ⊔ J * submoduleDep p dep K 1 (D + T * (1
          + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ←
        mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * submoduleDep p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * submoduleDep p dep K 1 (T * (1 + S))) * submoduleDep p dep K 1 D :=
            mul_le_mul' hspanImpl le_rfl
        _ = Submodule.span K {φ' ^ T} * submoduleDep p dep K 1 D ⊔
              J * (submoduleDep p dep K 1 (T * (1 + S)) * submoduleDep p dep K 1 D) := by
                  rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (submoduleDepBound p (by linarith))) (mul_le_mul'
              le_rfl ?_)
          refine (submoduleDepBound_10 p _ _).trans (submoduleDepBound p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * submoduleDep p dep K 1 D) = J * (Submodule.span K {ψ' ^ T} *
        submoduleDep p dep K 1 D) := by
                rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * submoduleDep p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (submoduleDepBound_10 p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact hZModIdentity_13
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (submoduleDepBound p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hZImpl)
end phi


section type
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)

private theorem subfieldIdentity_19 (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t)) (a : Fin (N - 1) →
    WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => kappa10 N q t + 1) :
    ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_38 p N q d t σ B M i g a) Q =
      ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_43 p N q d t M i g a)
        (ev (ResidueGeometry.PrimeFieldClosure p) _ (aevalIdentitySucc p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N fun k => (g.2 k : ℕ))
          (ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N (matrixWittVector p N q d σ B i
              g.1)) Q)) := by
  rw [subfieldInProof_38]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← subfieldIdentity, ← subfieldIdentity]

private theorem subfieldEqElimInr (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) (subfieldInProof_43 p N q d t M i g a)
        (X ⟨(0, 0), Nat.succ_pos (kappa10 N q t)⟩) = X (elimInr_16 (kappa10 N q t) (InrCarrierCarrier.u g, i)) := by
  refine (depEqCoeff (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : Fin (N + 1) => kappa10 N q t + 1) _ _).trans ?_
  simp [subfieldInProof_43, aevalIdentity, elimInr_16]

private theorem grpOverMemSubmoduleDep_15 (i : Fin d) (s : Finset (InrCarrier_2 N q (kappa5 N t))) :
    (∏ g ∈ s, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
        (InrCarrierCarrier.u g, i)) ^
        arithmeticRoth_7 N q t g) ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (∑ g ∈ s, (arithmeticRoth_7 N q t g : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (powMemDep (depMembership_4 p (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin
        d) (kappa10 N q t)
      (InrCarrierCarrier.maxLeRange, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.sum_insert hg]
    have h := powMemDep (depMembership_4 p (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d)
        (kappa10 N q t)
      (InrCarrierCarrier.u g, i)) (arithmeticRoth_7 N q t g)
    rw [mul_one] at h
    exact mulMemDep h ih

private theorem subfieldMemSubmodule_3 (wittVector_119 : PrimeCharPCondition_110) (hM : ¬ (p : ℤ) ∣ M)
    (hdetImpl : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (a : Fin (N - 1) → WittVector p
        (ResidueGeometry.PrimeFieldClosure p))
    (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => kappa10 N q t + 1) (γ : ℝ) (hP : P ∈ submoduleDep_2 p _ _ 1 γ)
    (hValueNonneg_24 : 0 ≤ γ) (hγ : γ ≤ kappa22 N q d t u)
    (hordImpl : ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ kappa5 N t) →
      ev (ResidueGeometry.PrimeFieldClosure p) _ (aevalIdentitySucc p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N e)
          (ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N (matrixWittVector p N q d σ B i
              f)) P) ∈
        submoduleInProof_130 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N ((kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) *
            kappa12 N q d t +
          (kappa10 N q t + 1) * (kappa5 N t + 1)))
    (g : InrCarrier_2 N q (kappa5 N t)) :
    ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_14 p N q d t (kappa10 N q t + 1) i a) P ∈
      Submodule.span (ResidueGeometry.PrimeFieldClosure p)
          {grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
              (InrCarrierCarrier.u g, i)) ^
            (arithmeticRoth_7 N q t g * kappa12 N q d t)} * submoduleDep p _ _ 1 ((kappa5 N t + 1) * (γ + 1)) ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) * submoduleDep p _ _ 1 ((kappa5 N t + 1) *
              (γ + 1)) := by
  classical
  haveI : CharP (ResidueGeometry.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p)).injective p
  have hr0 : (0 : ℝ) ≤ (kappa5 N t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (kappa5 N t : ℝ) := Nat.cast_nonneg _
  have hPle : P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 γ := depIffSupport.2 fun b hb => (depIffSupport_2.1 hP b hb).le
  have hPx : ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_14 p N q d t (kappa10 N q t + 1) i
      a) P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 γ := by
    have h := depMemSubmoduleDep_4 (fun _ : Fin N => kappa10 N q t + 1)
      (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (subfieldInProof_14 p N q d t (kappa10 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using subfieldMemSubmoduleDep_6 p N q d t i a j hl) hPle
    simpa using h
  by_cases hG : arithmeticRoth_7 N q t g = 0
  · rw [hG, zero_mul, pow_zero]
    refine Submodule.mem_sup_left ?_
    rw [← one_mul (ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_14 p N q d t (kappa10 N q t + 1) i a) P)]
    exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (submoduleDepBound p (by
        nlinarith) hPx)
  set e : Fin N → ℕ := fun k => (g.2 k : ℕ) with measurableEquivPiFinSuccAbove
  have hLtSuccIffIdentity_2 : ∀ k, e k ≤ kappa5 N t := fun k => Nat.lt_succ_iff.1 (g.2 k).isLt
  have logSc : arithmeticRoth_7 N q t g = kappa9 N q t * ((∑ k, e k) - 1) - kappa8 N q := rfl
  have hsum : 1 ≤ ∑ k, e k := by
    by_contra h
    push_neg at h
    apply hG
    rw [logSc, Nat.lt_one_iff.1 h]
    simp
  have he0 : e ≠ 0 := by
    intro h
    rw [h] at hsum
    simp at hsum
  have hEquivIdentity : kappa8 N q ≤ kappa9 N q t * ((∑ k, e k) - 1) := by
    by_contra h
    push_neg at h
    exact hG (by rw [logSc]; omega)
  have hMulIdentity_145 : ((arithmeticRoth_7 N q t g * kappa12 N q d t : ℕ) : ℝ) =
      (kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) * kappa12 N q d t := by
    rw [logSc, Nat.cast_mul, Nat.cast_sub hEquivIdentity, Nat.cast_mul, Nat.cast_sub hsum]
    push_cast
    ring
  have hx : ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_14 p N q d t (kappa10 N q t + 1) i a) P =
      ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_38 p N q d t σ B M i g a + subfieldInProof_45 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁
          j₂ i g a) P :=
    DFunLike.congr_fun (evalIdentity_5 fun j => wittVectorIdentity_44 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ hM
        hdetImpl i g a j) P
  have hsplit := supportLtMonomial (k := kappa22 N q d t u) P hP hγ hr0
    (subfieldInProof_38 p N q d t σ B M i g a) (subfieldInProof_45 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a)
    (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) (subfieldInProof_44 p N q d t σ B M i g a)
    (fun j l hl => coeffMemSubmoduleDep_6 p N q d t σ B M i g a j hl)
    (fun j l hl => coeffMemSubmoduleDep_8 p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_38 p N q d t σ B M i g a +
    subfieldInProof_45 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a) P) (∑ I ∈ (isRelPrimeBind p _ (ResidueGeometry.PrimeFieldClosure p) P).support
        with asIdealEqP p 1 I < 1,
      ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_38 p N q d t σ B M i g a) (D p (ResidueGeometry.PrimeFieldClosure p) I P) *
        ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_45 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (submoduleDepBound p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : asIdealEqP p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ asIdealEqP p 1 I := degreeNonneg (fun _ => zero_le_one) I
  have hSubfieldIdentity_12 := wittVector_119 p (ResidueGeometry.PrimeFieldClosure p) N (kappa5 N t) (kappa10 N q t) 1 (matrixWittVector p N q d σ B i g.1) e P _
    (detNeZero_9 (p := p) (N := N) (q := q) (d := d) σ B hdetImpl i g.1) hLtSuccIffIdentity_2 (hordImpl g.1
        e he0 hLtSuccIffIdentity_2) I
    (by exact_mod_cast hI1.le)
  have hValuationIdentityIdentity : ev (ResidueGeometry.PrimeFieldClosure p) _ (aevalIdentitySucc p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N e)
      (ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N (matrixWittVector p N q d σ B i g.1))
        (D p (ResidueGeometry.PrimeFieldClosure p) I P)) ∈
      submoduleInProof_130 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N ((arithmeticRoth_7 N q t g * kappa12 N q d t : ℕ) : ℝ) := by
    rw [hMulIdentity_145]
    convert hSubfieldIdentity_12 using 2
    push_cast
    ring
  have hDegreeEqWithBot := addMemSubmoduleDep (p := p) (N := N) (t := t) (kappa10 N q t) e hLtSuccIffIdentity_2 (matrixWittVector p N q d
      σ B i g.1)
    (depIffSupport.2 fun b hb => (depIffSupport_2.1 (depMembership_10 I hP) b hb).le)
  obtain ⟨Q', hQ', hDerivativeIdentity_9⟩ := qEqSuccPos p (kappa10 N q t) N (arithmeticRoth_7 N q t g *
      kappa12 N q d t)
    le_rfl hValuationIdentityIdentity hDegreeEqWithBot
  have hbase : ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_38 p N q d t σ B M i g a) (D p (ResidueGeometry.PrimeFieldClosure p) I P) =
      grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.u
              g, i)) ^
              (arithmeticRoth_7 N q t g * kappa12 N q d t) *
        ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_43 p N q d t M i g a) Q' := by
    rw [subfieldIdentity_19, hQ', map_mul, map_pow, subfieldEqElimInr, grpOverEqElimInr_2, ← pow_mul]
  have hSubfieldMembership_2 : ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_43 p N q d t M i g a) Q' ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 ((kappa5 N t + 1) * γ) := by
    have h := depMemSubmoduleDep_4 (fun _ : Fin (N + 1) => kappa10 N q t + 1)
      (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (subfieldInProof_43 p N q d t M i g
          a) zero_le_one
      (fun k l hl => by simpa using coeffMemSubmoduleDep_9 p N q d t M i g a k hl) hDerivativeIdentity_9
    refine submoduleDepBound p ?_ h
    have : (0 : ℝ) ≤ ((arithmeticRoth_7 N q t g * kappa12 N q d t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hWittVectorIdentity_2 : ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_45 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a) (monomial I 1) ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (kappa5 N t + 1) := by
    have hmonImpl : (monomial I (1 : ResidueGeometry.PrimeFieldClosure p)) ∈ submoduleDep p (fun _ : Fin N => kappa10 N q t +
        1) (ResidueGeometry.PrimeFieldClosure p) 1
        (asIdealEqP p 1 I) := depIffSupport.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := depMemSubmoduleDep_4 (fun _ : Fin N => kappa10 N q t + 1)
      (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (subfieldInProof_45 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl
          j₁ j₂ i g a) hr0
      (fun j l hl => coeffMemSubmoduleDep_7 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a j hl) hmonImpl
    exact submoduleDepBound p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact submoduleDepBound p (by nlinarith) (mulMemDep hSubfieldMembership_2 hWittVectorIdentity_2)
end type


section top

theorem haveICharP_4 : PrimeWittVectorCondition_26 := by
  intro wittVector_119 N q d t u hN hd p _ hkp R _ σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ hM hdetImpl i a P γ hP hγ hordImpl
  classical
  haveI : CharP (ResidueGeometry.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, subfieldInProof_24, map_zero, mul_zero]
    exact zero_mem _
  have hValueNonneg_24 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← depIffSupport_2.1 hP b (mem_support_iff.2 hb)]
    exact degreeNonneg (fun _ => zero_le_one) b
  have hKBound_4 : γ ≤ kappa22 N q d t u := hγ.trans (by exact_mod_cast unfoldLeTransLe_2 N q d t u)
  have hr0 : (0 : ℝ) ≤ (kappa5 N t : ℝ) := Nat.cast_nonneg _
  set J := submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
    (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) with hJImpl
  set D : ℝ := ((kappa5 N t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_14 p N q d t (kappa10 N q t + 1) i
      a) P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 D := by
    have hPle : P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 γ := depIffSupport.2 fun b hb => (depIffSupport_2.1 hP b hb).le
    have h := depMemSubmoduleDep_4 (fun _ : Fin N => kappa10 N q t + 1)
      (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (subfieldInProof_14 p N q d t (kappa10 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using subfieldMemSubmoduleDep_6 p N q d t i a j hl) hPle
    refine submoduleDepBound p ?_ h
    nlinarith
  have hc : ((M : ResidueGeometry.PrimeFieldClosure p) ^ kappa15 N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p M).1 h)
  have h4 := pMemSubmodule_2 p J
    (fun g => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
        (InrCarrierCarrier.u g, i)))
    (fun g => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
        (InrCarrierCarrier.A g, i)))
    (arithmeticRoth_7 N q t) (kappa12 N q d t) _ hc (fun g => depMembership_4 p _ _) (fun g => depMembership_4 p _ _)
    (grpOverMemSubmodule_9 p N q d t u σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i) hPx
    (fun g => subfieldMemSubmodule_3 p N q d t u σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ wittVector_119 hM hdetImpl i a P γ hP hValueNonneg_24
        hKBound_4 hordImpl g)
  rw [Nat.cast_sum] at h4
  have hS0 : (0 : ℝ) ≤ ∑ g : InrCarrier_2 N q (kappa5 N t), (arithmeticRoth_7 N q t g : ℝ) :=
    Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
  have hValueNonneg_52 : (0 : ℝ) ≤ D + Fintype.card (InrCarrier_2 N q (kappa5 N t)) * kappa12 N q d t *
      (1 + ∑ g : InrCarrier_2 N q (kappa5 N t), (arithmeticRoth_7 N q t g : ℝ)) := by
    have hD0 : 0 ≤ D := mul_nonneg (by linarith) (by linarith)
    exact add_nonneg hD0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by
        linarith))
  have h5 := powMemSubmodule_7 p J (kappa12 N q d t) hS0 hValueNonneg_52 (depMembership_4
      p _ _) (depMembership_4 p _ _)
    (grpOverMemSubmoduleDep_15 p N q d t i Finset.univ) (grpOverMemSubmodule_7 p N q d t u σ B finiteIndexInProof_15 M M₀
        jjImpl j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine submoduleBound_38 p _ _ ?_ h5
  have hcard : (Fintype.card (InrCarrier_2 N q (kappa5 N t)) : ℝ) = kappa20 N q t := by
    simp [InrCarrier_2, kappa20, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hSLeMul : ∑ g : InrCarrier_2 N q (kappa5 N t), (arithmeticRoth_7 N q t g : ℝ) ≤ kappa20 N q t * kappa15 N q t := by
    calc ∑ g : InrCarrier_2 N q (kappa5 N t), (arithmeticRoth_7 N q t g : ℝ) ≤ ∑ _g : InrCarrier_2 N q (kappa5 N t), (kappa15
           N q t : ℝ) :=
          Finset.sum_le_sum fun g _ => by exact_mod_cast unfoldSumLeSumLe N q t g
      _ = kappa20 N q t * kappa15 N q t := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  have hValuedStrictBound : (((kappa5 N t + 1) * (kappa14 N q d t + 1) + (kappa20 N q t + 1) * kappa12 N q d t *
      (1 + kappa20 N q t * kappa15 N q t) + kappa12 N q d t : ℕ) : ℝ) ≤ arithmeticRoth_15 N q d t := by
    exact_mod_cast addBound_365 N q d t
  push_cast at hValuedStrictBound
  rw [hcard, hD]
  have hT : (0 : ℝ) ≤ kappa12 N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ kappa20 N q t := Nat.cast_nonneg _
  have h1 : ((kappa5 N t : ℝ) + 1) * (γ + 1) ≤ ((kappa5 N t : ℝ) + 1) * (kappa14 N q d t + 1) := by
    have : γ ≤ kappa14 N q d t := hγ
    nlinarith
  have h2 : (kappa20 N q t : ℝ) * kappa12 N q d t * (1 + ∑ g : InrCarrier_2 N q (kappa5 N t), (arithmeticRoth_7 N q t g
      : ℝ)) ≤
      kappa20 N q t * kappa12 N q d t * (1 + kappa20 N q t * kappa15 N q t) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn hT)
  have h3 : (kappa12 N q d t : ℝ) * (1 + ∑ g : InrCarrier_2 N q (kappa5 N t), (arithmeticRoth_7 N q t g : ℝ)) ≤
      kappa12 N q d t * (1 + kappa20 N q t * kappa15 N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end ExplicitBounds.SubspaceTheorem
