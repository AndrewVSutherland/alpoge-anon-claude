import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.SystemValuation

noncomputable section

namespace Arithmetic.MilnorWood.Cone

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality

namespace freeNeZero

theorem mvPolynomialIdentity_18 {σ A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem isPoint_3 (Q : System) {A B : Type} [Field A] [Field B] (g : A →+* B)
    (x : Fin Q.N → A) (h : Q.IsPointInProof (g ∘ x)) : Q.IsPointInProof x := by
  obtain ⟨h1, l, h2⟩ := h
  refine ⟨fun i => ?_, l, fun h0 => h2 ?_⟩
  · have h3 := h1 i
    rw [← mvPolynomialIdentity_18] at h3
    exact (map_eq_zero g).mp h3
  · rw [← mvPolynomialIdentity_18, h0, map_zero]

theorem mulIdentity_82 {K : Type} [Field K] [CharZero K] {m : ℕ} (g : Fin m → K)
    (D : Fin m → Derivation ℚ K K) (z : K) : (∑ i, g i • D i) z = ∑ i, g i * D i z := by
  simp

theorem basisDerivation_4 {K : Type} [Field K] [CharZero K] {m : ℕ} (hDE : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3)
    (T : Fin m → K) (hT : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T)
    (D : Fin m → Derivation ℚ K K) (c : Fin m → K) (hc : ∀ i, c i ≠ 0)
    (hD : ∀ i j, D i (T j) = if i = j then c i else 0) :
    ∃ b : Basis (Fin m) K (Derivation ℚ K K), ⇑b = D := by
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrArg (fun d : Derivation ℚ K K => d (T i)) hg
    simp only [mulIdentity_82, hD, Derivation.coe_zero, Pi.zero_apply] at h1
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hc i)
  have hspImpl : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have hd : d = ∑ i, (d (T i) / c i) • D i := by
      have h := hDE K ⊥ K (Fin m) T hT (d - ∑ i, (d (T i) / c i) • D i) (fun z hz => by
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
        exact Derivation.map_algebraMap _ q) (fun j => by
        rw [Derivation.coe_sub, Pi.sub_apply, mulIdentity_82]
        simp only [hD, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [div_mul_cancel₀ _ (hc j), sub_self])
      exact sub_eq_zero.mp h
    rw [hd]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli hspImpl, Basis.coe_mk hli hspImpl⟩

end freeNeZero

theorem freeNeZero : SubmoduleConditionConeCondition_2 := by
  intro hDD hDE hSLImpl Q n c j k X R x hL hF hS
  obtain ⟨hptImpl, splitsMinpoly, hc, ⟨p₀, hSystem_9, hx₀⟩, hτ⟩ := hS
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  have hW : 0 < Q.W := hL.weights.1
  obtain ⟨hAlgebraMap_6, hSubmoduleIdentity_26, hAlgebraMap_11⟩ := hSLImpl Q X.K R.Ω (algebraMap X.K R.Ω) x R.u hL hptImpl hu0
  obtain ⟨hSystem_14, hSystem_16, -⟩ := hAlgebraMap_11 splitsMinpoly
  obtain ⟨y, distInProof_13⟩ : ∃ y, Q.coneImpl R x = y := ⟨_, rfl⟩
  have e : Q.evalIff R.u (algebraMap X.K R.Ω ∘ x) = y := distInProof_13
  rw [e] at hAlgebraMap_6 hSubmoduleIdentity_26 hSystem_14 hSystem_16
  rw [distInProof_13]
  set K : IntermediateField ℚ R.Ω := gen y with hK
  have hmem : ∀ p, y p ∈ K := fun p => IntermediateField.subset_adjoin ℚ _ ⟨p, rfl⟩
  have hSubgroupIdentity_5 : ∀ p, Q.pow y p ∈ K := by
    intro p
    unfold System.pow
    split_ifs
    · exact pow_mem (hmem p) _
    · exact zero_mem _
  have hZpowNonneg : Q.pow x p₀ = 1 := by
    simp [System.pow, hSystem_9, hx₀]
  have hT0Impl : Q.pow y p₀ = R.u ^ Q.W := by rw [hSubmoduleIdentity_26 p₀, hZpowNonneg, map_one, mul_one]
  have hElimInrIdentity : R.u ^ Q.W ∈ K := hT0Impl ▸ hSubgroupIdentity_5 p₀
  have hMaximalIdealIdentity_3 : ∀ q : X.K, (∃ p, Q.pow x p = q) → algebraMap X.K R.Ω q ∈ K := by
    rintro q ⟨p, rfl⟩
    have h : algebraMap X.K R.Ω (Q.pow x p) = Q.pow y p / R.u ^ Q.W := by
      rw [hSubmoduleIdentity_26 p]
      field_simp
    rw [h]
    exact div_mem (hSubgroupIdentity_5 p) hElimInrIdentity
  obtain ⟨x', hx'⟩ : ∃ x' : Fin Q.N → K, ∀ p, (x' p : R.Ω) = y p :=
    ⟨fun p => ⟨y p, hmem p⟩, fun _ => rfl⟩
  have hMvPolynomialIdentity_35 : (algebraMap K R.Ω ∘ x') = y := funext hx'
  obtain ⟨T, hSystem_10, hTs⟩ : ∃ T : Fin (n + 1) → K, (T 0 : R.Ω) = R.u ^ Q.W ∧
      ∀ l, (T l.succ : R.Ω) = algebraMap X.K R.Ω (X.τ l) :=
    ⟨Fin.cons ⟨_, hElimInrIdentity⟩ (fun l => ⟨_, hMaximalIdealIdentity_3 _ (hτ l)⟩), rfl, fun _ => rfl⟩
  have hi1 : AlgebraicIndependent X.K (fun _ : Unit => R.u ^ Q.W) :=
    algebraicIndependent_unique_type_iff.mpr (R.free.pow hW)
  have hi2Impl := X.basis.1.sumElim_comp hi1
  let ε : Fin (n + 1) → Unit ⊕ Fin n := Fin.cons (Sum.inl ()) Sum.inr
  have hε : Function.Injective ε := by
    intro a b hab
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp_all [ε]
  have hAlgebraicIndependentEqBy_3 : AlgebraicIndependent ℚ T := by
    apply AlgebraicIndependent.of_comp (IntermediateField.val K)
    have h3 := hi2Impl.comp ε hε
    convert h3 using 1
    funext a
    cases a using Fin.cases
    · simp [ε, hSystem_10]
    · simp [ε, hTs]
  have halg : ∀ (z : K) (q : X.K), (z : R.Ω) = algebraMap X.K R.Ω q →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) z := by
    intro z q hZcLeLog_2
    by_contra htrImpl
    have h1 := (hAlgebraicIndependentEqBy_3.option_iff_transcendental z).mpr htrImpl
    have h2 := h1.comp (Option.map Fin.succ) (Option.map_injective (Fin.succ_injective _))
    have h3 := h2.map' (f := IntermediateField.val K) Subtype.val_injective
    have h4 : AlgebraicIndependent ℚ (fun o : Option (Fin n) => o.elim q X.τ) := by
      apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ X.K R.Ω)
      convert h3 using 1
      funext o
      cases o <;> simp [hZcLeLog_2, hTs]
    exact ((X.basis.1.option_iff_transcendental q).mp h4) (X.basis.isAlgebraic.isAlgebraic q)
  have hIsAlgebraicEqIsIntegral : ∀ p, IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) (x' p) := by
    intro p
    obtain ⟨-, hneg, -, -⟩ := hL.point X.K x hptImpl
    by_cases hwp : 0 < Q.wt p
    · have hdvd := hL.weights.2.1 p hwp.ne'
      have hle : Q.wt p ≤ (Q.W : ℤ) := Int.le_of_dvd (by exact_mod_cast hW) hdvd
      have hm : 0 < Q.W / (Q.wt p).toNat := Nat.div_pos (by omega) (by omega)
      apply IsAlgebraic.of_pow hm
      have hq := hMaximalIdealIdentity_3 (Q.pow x p) ⟨p, rfl⟩
      have hsplit : x' p ^ (Q.W / (Q.wt p).toNat) = T 0 * ⟨_, hq⟩ := by
        apply Subtype.ext
        have h := hSubmoduleIdentity_26 p
        simp only [System.pow, hwp, ite_true] at h
        simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul, hx', hSystem_10]
        rw [h]
        simp [System.pow, hwp]
      rw [hsplit]
      refine IsAlgebraic.mul ?_ (halg _ _ rfl)
      exact isAlgebraic_algebraMap (⟨T 0, Algebra.subset_adjoin ⟨0, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range T))
    · rcases hneg p (not_lt.mp hwp) with h0 | ⟨hw0, h1⟩
      · refine halg _ 0 ?_
        rw [hx', ← distInProof_13]
        simp [System.coneImpl, System.evalIff, h0]
      · refine halg _ 1 ?_
        rw [hx', ← distInProof_13]
        simp [System.coneImpl, System.evalIff, h1, hw0]
  have hgen : gen x' = ⊤ := by
    apply IntermediateField.lift_injective K
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    congr 2
  have hIsAlgebraicEqBy_11 : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    have hle : gen x' ≤
        (algebraicClosure (IntermediateField.adjoin ℚ (Set.range T)) K).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨p, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact IntermediateField.isAlgebraic_adjoin_iff.mpr (hIsAlgebraicEqIsIntegral p)
    rw [hgen] at hle
    exact ⟨fun z => mem_algebraicClosure_iff.mp
      ((IntermediateField.mem_restrictScalars ℚ).mp (hle (IntermediateField.mem_top)))⟩
  have hT : IsTranscendenceBasis ℚ T := hAlgebraicIndependentEqBy_3.isTranscendenceBasis_iff_isAlgebraic.mpr hIsAlgebraicEqBy_11
  have : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ K) :=
    Algebra.IsIntegral.of_finite ℚ _
  have hT' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).mp hT
  obtain ⟨D, -, hSpanGtWithLp⟩ := hDD K ⊥ (Fin (n + 1)) T hT'
  have hAlgebraMapNeNeEq : ((Q.W : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  have hTableDistinct : T 0 ≠ 0 := by
    intro h
    apply pow_ne_zero Q.W hu0
    rw [← hSystem_10, h, ZeroMemClass.coe_zero]
  let D' : Fin (n + 1) → Derivation ℚ K K :=
    Fin.cons (((Q.W : K) * T 0) • D 0) (fun i => D i.succ)
  let continuousGtFderiv : Fin (n + 1) → K := Fin.cons ((Q.W : K) * T 0) (fun _ => 1)
  have hComputableGt : ∀ i, continuousGtFderiv i ≠ 0 := by
    intro i
    cases i using Fin.cases
    · exact mul_ne_zero hAlgebraMapNeNeEq hTableDistinct
    · exact one_ne_zero
  have hD' : ∀ i l, D' i (T l) = if i = l then continuousGtFderiv i else 0 := by
    intro i l
    cases i using Fin.cases
    · simp only [D', continuousGtFderiv, Fin.cons_zero, Derivation.smul_apply, hSpanGtWithLp, smul_eq_mul]
      split_ifs <;> simp
    · simp only [D', continuousGtFderiv, Fin.cons_succ, hSpanGtWithLp]
  obtain ⟨b, hb⟩ := freeNeZero.basisDerivation_4 hDE T hT' D' continuousGtFderiv hComputableGt hD'
  have hrel : ∀ a (z : K), R.D a (z : R.Ω) = ((D' a z : K) : R.Ω) := by
    intro a
    have hbot : ∀ z ∈ (⊥ : IntermediateField ℚ K),
        ((R.D a).compAlgebraMap K - (Algebra.linearMap K R.Ω).compDer (D' a)) z = 0 := by
      intro z hz
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
      exact Derivation.map_algebraMap _ q
    have argumentInProof : ∀ i,
        ((R.D a).compAlgebraMap K - (Algebra.linearMap K R.Ω).compDer (D' a)) (T i) = 0 := by
      intro i
      rw [Derivation.coe_sub, Pi.sub_apply, sub_eq_zero, Derivation.compAlgebraMap_apply]
      change R.D a (algebraMap K R.Ω (T i)) = algebraMap K R.Ω (D' a (T i))
      rw [hD']
      simp only [IntermediateField.algebraMap_apply]
      cases a using Fin.cases with
      | zero =>
        cases i using Fin.cases with
        | zero =>
          rw [hSystem_10, Derivation.leibniz_pow, R.euler.1]
          simp [continuousGtFderiv, hSystem_10, nsmul_eq_mul, smul_eq_mul, pow_sub_one_mul hW.ne']
        | succ l1 =>
          have hNeInProof : (0 : Fin (n + 1)) ≠ l1.succ := (Fin.succ_ne_zero l1).symm
          rw [hTs, R.euler.2]
          simp [hNeInProof]
      | succ j1Impl =>
        cases i using Fin.cases with
        | zero =>
          rw [hSystem_10, Derivation.leibniz_pow, (R.extend _).1]
          simp
        | succ l1 =>
          rw [hTs, (R.extend _).2, X.dual]
          by_cases hjl : j1Impl = l1 <;> simp [continuousGtFderiv, hjl]
    have h := hDE K ⊥ R.Ω (Fin (n + 1)) T hT' _ hbot argumentInProof
    intro z
    have h2 := congrArg (fun d : Derivation ℚ K R.Ω => d z) h
    simpa [sub_eq_zero] using h2
  have hlv : ∀ v : Fin (n + 1) → K,
      algebraMap K R.Ω (eNNReal_2 (⇑b) v) = eNNReal_2 R.D (fun i => (v i : R.Ω)) := by
    intro v
    unfold eNNReal_2
    rw [RingHom.map_det, hb]
    congr 1
    ext a i
    simp [hrel]
  have hAlgebraMapIdentity_175 : ∀ p, algebraMap K R.Ω (Q.pow x' p) = Q.pow y p := by
    intro p
    unfold System.pow
    split_ifs <;> simp [hx']
  have hIsPointIdentity_2 : Q.IsPointInProof x' :=
    freeNeZero.isPoint_3 Q (algebraMap K R.Ω) x' (by rw [hMvPolynomialIdentity_35]; exact hAlgebraMap_6)
  obtain ⟨f, rEqZero, hFMemO⟩ := hF K R.Ω (n + 1) c j k x' b (Nat.succ_pos n) hIsPointIdentity_2 hgen
    (by rw [hMvPolynomialIdentity_35]; exact hSystem_14)
    (by rw [hMvPolynomialIdentity_35, hSystem_16]; exact (Set.encard_image_le _ _).trans hc)
  refine ⟨(f : R.Ω), f.2, (map_ne_zero (algebraMap K R.Ω)).mpr rEqZero, fun O hO => ?_⟩
  obtain ⟨v, hunit, hineq⟩ := hFMemO O hO
  refine ⟨fun i => (v i : R.Ω), fun i => (v i).2, fun hG => ?_, fun a ha B hB hBLtP p => ?_⟩
  · rw [← hMvPolynomialIdentity_35] at hG
    exact hunit hG
  · have h := hineq a (by rw [hMvPolynomialIdentity_35]; exact ha) B hB (fun p => by rw [hAlgebraMapIdentity_175 p]; exact hBLtP p) p
    have e1 : algebraMap K R.Ω (Q.pow x' p ^ k * f) = Q.pow y p ^ k * (f : R.Ω) := by
      rw [map_mul, map_pow, hAlgebraMapIdentity_175]
      rfl
    rw [e1, hlv, show n + 1 + 2 = n + 3 from rfl] at h
    exact h

end Arithmetic.MilnorWood.Cone
