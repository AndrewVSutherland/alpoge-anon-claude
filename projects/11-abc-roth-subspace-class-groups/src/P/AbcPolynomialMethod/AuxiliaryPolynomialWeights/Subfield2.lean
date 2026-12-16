import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.Subfield
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.ElimInr
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.SubfieldMemSubmoduleDep
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.SupportLtMonomial
import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.PMemSubmodule

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem submoduleDepBound {a b : ℝ} (h : a ≤ b) : submoduleDep p dep K 1 a ≤ submoduleDep p dep K 1 b :=
  fun _ hQ => depIffSupport.2 fun c hc => (depIffSupport.1 hQ c hc).trans h

private theorem submoduleDepBound_10 (a b : ℝ) : submoduleDep p dep K 1 a * submoduleDep p dep K 1 b ≤
    submoduleDep p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mulMemDep hx hy

private theorem submoduleBound_38 (v : idealMvPowerSeries K dep) (J : Submodule K (idealMvPowerSeries K dep)) {D D' : ℝ}
    (h : D ≤ D') :
    Submodule.span K {v} * submoduleDep p dep K 1 D ⊔ J * submoduleDep p dep K 1 D ≤
      Submodule.span K {v} * submoduleDep p dep K 1 D' ⊔ J * submoduleDep p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (submoduleDepBound p h)) (mul_le_mul' le_rfl (submoduleDepBound p h))

private theorem grpOverEqElimInr_2 (m : ℕ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) = X (elimInr_16 m l) ^ p ^ m := by
  rw [grpOver, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem depMembership_4 (m : ℕ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) ∈ submoduleDep p _ K 1 1 := by
  rw [grpOverEqElimInr_2, X_pow_eq_monomial, depIffSupport]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqOne]
end sub

section num
private theorem addBound_643 (N q d t : ℕ) :
    (matrixZModEqProd N q t + 1) * (explicitBounds_27 N q d t + 1) + (explicitBounds_22 N q t + 1) * explicitBounds_8 N q d
             t * (1 + explicitBounds_22 N q t * explicitBounds_21 N q t) +
      explicitBounds_8 N q d t ≤ explicitBounds_35 N q d t := by
  unfold explicitBounds_35
  have hr : matrixZModEqProd N q t + 1 ≤ explicitBounds_8 N q d t := by
    unfold explicitBounds_8
    nlinarith [Nat.zero_le ((4 * explicitBounds_10 N q t + 3) * (explicitBounds_10 N q t + 1) * (matrixZModEqProd N q t + 1)),
        Nat.zero_le (explicitBounds_10 N q t)]
  set T := explicitBounds_8 N q d t
  set morSubalgebraEndGt := explicitBounds_27 N q d t
  set valuationLtIsAlgebraic := explicitBounds_21 N q t
  set x := explicitBounds_22 N q t
  set e := eD N q d t
  set B := T * (e + 1) + morSubalgebraEndGt + valuationLtIsAlgebraic + x + 4 with hB
  have hTB : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : valuationLtIsAlgebraic + 1 ≤ B := by omega
  have hdB : morSubalgebraEndGt + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have frameInProof_3 : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (matrixZModEqProd N q t + 1) * (morSubalgebraEndGt + 1) ≤ B ^ 3 * (morSubalgebraEndGt + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans hTB).trans frameInProof_3)
  have h2 : (x + 1) * T * (1 + x * valuationLtIsAlgebraic) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * valuationLtIsAlgebraic ≤ (x + 1) * (valuationLtIsAlgebraic + 1) := by nlinarith
    have e2 : T * ((x + 1) * (valuationLtIsAlgebraic + 1)) ≤ B * (B * B) := Nat.mul_le_mul hTB (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * valuationLtIsAlgebraic) ≤ (x + 1) * (T * ((x + 1) * (valuationLtIsAlgebraic + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := hTB.trans frameInProof_3
  calc (matrixZModEqProd N q t + 1) * (morSubalgebraEndGt + 1) + (x + 1) * T * (1 + x * valuationLtIsAlgebraic) + T
      ≤ B ^ 3 * (morSubalgebraEndGt + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (morSubalgebraEndGt + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ hdB
    _ = B ^ 4 := by ring

private theorem unfoldLeTransLe_3 (N q d t u : ℕ) : explicitBounds_27 N q d t ≤ primeWittVector N q d t u := by
  unfold primeWittVector
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem oneBound_227 (N q d t u : ℕ) : 1 ≤ primeWittVector N q d t u := by
  unfold primeWittVector
  exact Nat.one_le_pow _ _ (by omega)

end num


def subfieldInProof_108 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (i : Fin d) (g : Fin q) :
    idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1 :=
  ∏ k, grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.u g k, i)) ^ explicitBounds_11 N q t

section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem grpOverMemSubmodule_7 :
    grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.existsMatrixTrace, i)) -
            grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.maxLeRange, i)) *
              ∏ g, subfieldInProof_108 p N q d t i g ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
        (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)) := by
  have h := elimInrHsupp_2 N q d t u p R σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (.inr (.inr (.inl 1))) i
      (oneBound_227 N q d t u)
  convert h using 1
  simp [mvPolynomialInProof_102, mvPolynomialInProof_155, mvPolynomialInProof_257, subfieldInProof_108, map_sub, map_mul, map_prod, map_pow]

private theorem grpOverMemSubmodule_9 :
    (∑ g : Fin q, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        (X (InrCarrier.A g, i)) * ∏ g' ∈ Finset.univ.erase g, subfieldInProof_108 p N q d t i g') -
        C ((M : ResidueGeometry.PrimeFieldClosure p) ^ explicitBounds_21 N q t) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
        (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)) := by
  have h := elimInrHsupp_2 N q d t u p R σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (oneBound_227 N q d t u)
  convert h using 1
  simp [mvPolynomialInProof_102, mvPolynomialInProof_155, mvPolynomialInProof_257, subfieldInProof_108, mvPolynomialInProof_254, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem powMemSubmodule_7 (J : Submodule K (idealMvPowerSeries K dep)) {φ' ψ' V : idealMvPowerSeries K dep} {S D : ℝ}
    (T : ℕ) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hφ : φ' ∈ submoduleDep p dep K 1 1) (hψ : ψ' ∈ submoduleDep p dep K 1 1) (hV : V ∈ submoduleDep p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : idealMvPowerSeries K dep}
    (hZImpl : Z ∈ Submodule.span K {V ^ T} * submoduleDep p dep K 1 D ⊔ J * submoduleDep p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * submoduleDep p dep K 1 (D + T * (1 + S)) ⊔
      J * submoduleDep p dep K 1 (D + T * (1 + S)) := by
  have hT0Impl : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have hZModIdentity_13 : ψ' ^ T ∈ submoduleDep p dep K 1 T := by simpa using powMemDep hψ T
  have hgeom : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ submoduleDep p dep K 1
      (T * (1 + S)) := by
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
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K
      {V ^ T} * submoduleDep p dep K 1 D ⊔ J * submoduleDep p dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * submoduleDep p dep K 1 (D + T * (1 + S)) ⊔ J * submoduleDep p dep K 1
          (D + T * (1 + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton,
        ← mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * submoduleDep p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * submoduleDep p dep K 1 (T * (1 + S))) * submoduleDep p dep K 1 D :=
            mul_le_mul' hspanImpl le_rfl
        _ = Submodule.span K {φ' ^ T} * submoduleDep p dep K 1 D ⊔
              J * (submoduleDep p dep K 1 (T * (1 + S)) * submoduleDep p dep K 1 D) := by
                rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (submoduleDepBound p (by linarith)))
              (mul_le_mul' le_rfl ?_)
          refine (submoduleDepBound_10 p _ _).trans (submoduleDepBound p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * submoduleDep p dep K 1 D) =
            J * (Submodule.span K {ψ' ^ T} * submoduleDep p dep K 1 D) := by
            rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * submoduleDep p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (submoduleDepBound_10 p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact hZModIdentity_13
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (submoduleDepBound p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hZImpl)
end phi


section frame
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)

private theorem subfieldIdentity_50 (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => explicitBounds_10 N q t + 1) :
    ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_77 p N q d t σ B M i g a) Q =
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1)
          (fun k => aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
          (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.u g k, i) ^ matrixZModEqProd N q t * subfieldInProof_67 p N q d t M i g a k)
        (ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t) N (matrixWittVector_2 p N q d σ B i g))
            Q) := by
  rw [subfieldInProof_77]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← subfieldIdentity]

private theorem prodMemDep {α : Type} (i : Fin d) (s : Finset α) {c : ℝ}
    {f : α → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1}
    (h : ∀ x, f x ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 c) :
    ∏ x ∈ s, f x ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (powMemDep (depMembership_4 p (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrier N q d × Fin d) (explicitBounds_10 N q t)
        (InrCarrier.maxLeRange, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.card_insert_of_notMem hg, Nat.cast_succ, add_one_mul,
        add_comm _ c]
    exact mulMemDep (h g) ih

private theorem subfieldMemSubmoduleDep_25 (i : Fin d) (g : Fin q) :
    subfieldInProof_108 p N q d t i g ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (explicitBounds_21 N q t) := by
  refine submoduleDepBound p ?_ (prodMemDep p N q d t i _ fun k => powMemDep (depMembership_4 p _ _) _)
  rw [Finset.card_univ, Fintype.card_fin, mul_one]
  exact_mod_cast (Nat.mul_le_mul_left N (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans_eq
      (by unfold explicitBounds_21; ring)

private theorem subfieldMemSubmodule_4 (chartImpl : MatrixLinearIndependentCondition_3) (hcomapEq : PrimeCharPCondition_45) (hN : 1 ≤ N)
    (hM : ¬ (p : ℤ) ∣ M)
    (hdetImpl : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => explicitBounds_10 N q t + 1) (γ : ℝ) (hP : P ∈ submoduleDep_2 p _ _ 1 γ)
    (hValueNonneg_24 : 0 ≤ γ) (hγ : γ ≤ primeWittVector N q d t u)
    (hordImpl : ∀ f j, ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t) N
        (matrixWittVector_2 p N q d σ B i f)) P ∈
      submoduleDep_3 p _ _ (valuationLtOne_2 {j}) (kappa9 N q t * explicitBounds_8 N q d t + 1)) (g : Fin q) :
    ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) P ∈
      Submodule.span (ResidueGeometry.PrimeFieldClosure p) {subfieldInProof_108 p N q d t i g ^ explicitBounds_8 N q d t} * submoduleDep p _ _ 1
          ((matrixZModEqProd N q t + 1) * (γ + 1)) ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)) * submoduleDep p _ _ 1
              ((matrixZModEqProd N q t + 1) * (γ + 1)) := by
  classical
  haveI : CharP (ResidueGeometry.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p)).injective p
  have hr0 : (0 : ℝ) ≤ (matrixZModEqProd N q t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (matrixZModEqProd N q t : ℝ) := Nat.cast_nonneg _
  have hx : ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) P =
      ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_77 p N q d t σ B M i g a + subfieldInProof_76 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i
          g a) P :=
    DFunLike.congr_fun (evalIdentity_5 fun j => wittVectorIdentity_128 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ hM hdetImpl
        i g a j) P
  have hsplit := supportLtMonomial (k := primeWittVector N q d t u) P hP hγ hr0
    (subfieldInProof_77 p N q d t σ B M i g a) (subfieldInProof_76 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a)
    (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)) (subfieldInProof_66 p N q d t σ B M i g a)
    (fun j l hl => subfieldMemSubmoduleDep_11 p N q d t σ B M i g a j hl)
    (fun j l hl => subfieldMemSubmoduleDep_10 p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_77 p N q d t σ B M i g a +
    subfieldInProof_76 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a) P)
        (∑ I ∈ (isRelPrimeBind p _ (ResidueGeometry.PrimeFieldClosure p) P).support with asIdealEqP p 1 I < 1,
      ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_77 p N q d t σ B M i g a) (D p (ResidueGeometry.PrimeFieldClosure p) I P) *
        ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_76 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (submoduleDepBound p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : asIdealEqP p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ asIdealEqP p 1 I := degreeNonneg (fun _ => zero_le_one) I
  have hMLeR_2 : explicitBounds_10 N q t ≤ matrixZModEqProd N q t :=
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans
        (Nat.le_mul_of_pos_right _ t.succ_pos)
  have hDegreeEqWithBot := depMemSubmoduleDep_4 (fun _ : Fin N => explicitBounds_10 N q t + 1)
      (fun _ : Fin N => explicitBounds_10 N q t + 1) _ zero_le_one
    (fun k l hl => by simpa using coeffMemSubmoduleDep_16 p N (matrixWittVector_2 p N q d σ B i g) k hl)
    (depIffSupport.2 fun b hb => (depIffSupport_2.1 (depMembership_10 I hP) b hb).le.trans (sub_le_self γ hI0))
  obtain ⟨Q', hSubfieldMembership_2, hQ'⟩ := chartImpl p (ResidueGeometry.PrimeFieldClosure p) _ N _ _ (kappa9 N q t * explicitBounds_8 N q d t)
      (fun k => (InrCarrier.u g k, i)) _ _ _ hMLeR_2
    (fun k l hl => subfieldMemSubmoduleDep_13 p N q d t M i g a k hl) hDegreeEqWithBot fun k => by
      simpa using hcomapEq p (ResidueGeometry.PrimeFieldClosure p) N _ _ P _ 1
        (detNeZero_21 (p := p) (N := N) (q := q) (d := d) σ B hdetImpl i g)
            (hordImpl g) I hI1.le k
  have hbase : ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_77 p N q d t σ B M i g a) (D p (ResidueGeometry.PrimeFieldClosure p) I P) =
      subfieldInProof_108 p N q d t i g ^ explicitBounds_8 N q d t * Q' := by
    rw [subfieldIdentity_50, hQ', subfieldInProof_108, ← Finset.prod_pow]
    simp only [← pow_mul, explicitBounds_11, mul_assoc]
  have hWittVectorIdentity_2 : ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_76 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a) (monomial I 1) ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (matrixZModEqProd N q t + 1) := by
    have hmonImpl : (monomial I (1 : ResidueGeometry.PrimeFieldClosure p)) ∈ submoduleDep p (fun _ : Fin N => explicitBounds_10 N q t + 1)
        (ResidueGeometry.PrimeFieldClosure p) 1
        (asIdealEqP p 1 I) := depIffSupport.2 fun b hb => by
          rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := depMemSubmoduleDep_4 (fun _ : Fin N => explicitBounds_10 N q t + 1)
      (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (subfieldInProof_76 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a) hr0
      (fun j l hl => subfieldMemSubmoduleDep_15 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a j hl) hmonImpl
    exact submoduleDepBound p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact submoduleDepBound p (by nlinarith) (mulMemDep hSubfieldMembership_2 hWittVectorIdentity_2)
end frame


section top

theorem chartHcomapEq_2 : PrimeWittVectorCondition_40 := by
  intro chartImpl hcomapEq N q d t u hN hd p _ hkp R _ σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ hM hdetImpl i a P γ hP hγ hordImpl
  classical
  haveI : CharP (ResidueGeometry.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, subfieldInProof_10, map_zero, mul_zero]
    exact zero_mem _
  have hValueNonneg_24 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← depIffSupport_2.1 hP b (mem_support_iff.2 hb)]
    exact degreeNonneg (fun _ => zero_le_one) b
  have hKBound_4 : γ ≤ primeWittVector N q d t u := hγ.trans (by exact_mod_cast unfoldLeTransLe_3 N q d t u)
  have hr0 : (0 : ℝ) ≤ (matrixZModEqProd N q t : ℝ) := Nat.cast_nonneg _
  set J := submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
    (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)) with hJImpl
  set D : ℝ := ((matrixZModEqProd N q t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) P ∈ submoduleDep p _
      (ResidueGeometry.PrimeFieldClosure p) 1 D := by
    have hPle : P ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 γ := depIffSupport.2 fun b hb => (depIffSupport_2.1 hP b hb).le
    have h := depMemSubmoduleDep_4 (fun _ : Fin N => explicitBounds_10 N q t + 1)
      (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
      (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using subfieldMemSubmoduleDep_12 p N q d t i a j hl) hPle
    refine submoduleDepBound p ?_ h
    nlinarith
  have hc : ((M : ResidueGeometry.PrimeFieldClosure p) ^ explicitBounds_21 N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p M).1 h)
  have h4 := pMemSubmodule_7 p J (subfieldInProof_108 p N q d t i)
    (fun g => grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.A g, i)))
    (fun _ => explicitBounds_21 N q t) (explicitBounds_8 N q d t) _ hc (subfieldMemSubmoduleDep_25 p N q d t i) (fun g => depMembership_4 p _ _)
    (grpOverMemSubmodule_9 p N q d t u σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i) hPx
    (fun g => subfieldMemSubmodule_4 p N q d t u σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ chartImpl hcomapEq
        (by omega) hM hdetImpl i a P γ hP hValueNonneg_24 hKBound_4 hordImpl g)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul] at h4
  have hS0 : (0 : ℝ) ≤ q * explicitBounds_21 N q t := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hValueNonneg_52 : (0 : ℝ) ≤ D + q * explicitBounds_8 N q d t * (1 + q * explicitBounds_21 N q t) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith))
  have h5 := powMemSubmodule_7 p J (explicitBounds_8 N q d t) hS0 hValueNonneg_52 (depMembership_4 p _ _)
      (depMembership_4 p _ _)
    (by simpa using prodMemDep p N q d t i Finset.univ (subfieldMemSubmoduleDep_25 p N q d t i))
    (grpOverMemSubmodule_7 p N q d t u σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine submoduleBound_38 p _ _ ?_ h5
  have hq : (q : ℝ) ≤ explicitBounds_22 N q t := Nat.cast_le.2 (Nat.le_mul_of_pos_right q (by omega))
  have hSLeMul := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (explicitBounds_21 N q t))
  have hValuedStrictBound : (((matrixZModEqProd N q t + 1) * (explicitBounds_27 N q d t + 1) + (explicitBounds_22 N q t + 1) * explicitBounds_8 N q d t *
      (1 + explicitBounds_22 N q t * explicitBounds_21 N q t) + explicitBounds_8 N q d t : ℕ) : ℝ) ≤ explicitBounds_35 N q d t := by
    exact_mod_cast addBound_643 N q d t
  push_cast at hValuedStrictBound
  rw [hD]
  have hT : (0 : ℝ) ≤ explicitBounds_8 N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ explicitBounds_22 N q t := Nat.cast_nonneg _
  have h1 : ((matrixZModEqProd N q t : ℝ) + 1) * (γ + 1) ≤ ((matrixZModEqProd N q t : ℝ) + 1) * (explicitBounds_27 N q d t + 1) := by
    have : γ ≤ explicitBounds_27 N q d t := hγ
    nlinarith
  have h2 : (q : ℝ) * explicitBounds_8 N q d t * (1 + q * explicitBounds_21 N q t) ≤
      explicitBounds_22 N q t * explicitBounds_8 N q d t * (1 + explicitBounds_22 N q t * explicitBounds_21 N q t) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hq hT) (by linarith) (by linarith) (mul_nonneg hn hT)
  have h3 : (explicitBounds_8 N q d t : ℝ) * (1 + q * explicitBounds_21 N q t) ≤
      explicitBounds_8 N q d t * (1 + explicitBounds_22 N q t * explicitBounds_21 N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
