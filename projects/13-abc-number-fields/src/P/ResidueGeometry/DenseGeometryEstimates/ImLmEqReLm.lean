import P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_47

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n : ℕ}

def imLmEqReLm {N : ℕ} (E : MixedSampleSpace → Fin (n + 1) → ZMod N) (T : Finset (Fin (n + 1))) : MixedSampleSpace → T → ZMod N :=
  fun ω b => E ω b

theorem indepGt_3 {N : ℕ} [NeZero N] {Δ : Type} {E : MixedSampleSpace → Fin (n + 1) → ZMod N} {Z : MixedSampleSpace → Δ}
    (hE : IsUniformLocal E)
    (hEZ : Indep E Z) {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Indep (fun ω => E ω b) (pairVariables (imLmEqReLm E T) Z) :=
  indepGt_2 (IsUniformLocal.indepGt_4 (E := fun α ω => E ω α) hE (i := fun t : T => t.1) fun t h =>
      hb (h ▸ t.2))
    (hEZ.mono (fun _ _ e => congrArg (fun f : Fin (n + 1) → ZMod N => (f b, fun t : T => f t)) e)
        fun _ _ e => e)

theorem zModAddMonoidHom {N : ℕ} [NeZero N] {E : MixedSampleSpace → Fin (n + 1) → ZMod N} (hE : IsUniformLocal E) (i : Fin n)
    (v : ℤ) :
    IsUniformLocal (submoduleZMod_26 E i v) := by
  let f : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e
        e' => by
      funext a
      by_cases ha : a = i <;> simp [ha]
      ring
  have hs : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne'
  have hf : Function.Surjective f := fun u => by
    refine ⟨fun b => (Fin.snoc u 0 : Fin (n + 1) → ZMod N) b -
      if b = i.castSucc then v * (Fin.snoc u 0 : Fin (n + 1) → ZMod N) i.succ else 0, ?_⟩
    funext a
    by_cases ha : a = i <;> simp [f, ha, hs, Fin.castSucc_inj]
  exact hE.comp (cardEqFintypeCardCardSubtype f hf)

variable {l : ℝ≥0} {η : ℝ} {D : PrimeDigitModel W}

theorem submoduleMatrix_51 (L : GoodRuleTower D η l) (hparImpl : ResidueGeometry.IsAdmissibleWindow p η l) {j : ℕ} (hj : j ≤ n)
    {E : MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal E) : IsPolarToInvariants (toNNRealSubmodule_2 η l • (L.G j).up n E) ∧ IsFixedByStabilizer E (toNNRealSubmodule_2 η l • (L.G j).up n E) :=
  have h := ((L.good j).matrixGtIndicatorBase hparImpl hj).1
  ⟨(h.isCentered E hE).smul _, submoduleMatrix_7 (h.eqv.aevalEqU hE) _⟩

theorem spanIdentity_97 (nameInProof_2 : PrimeNeZeroCondition_6) (castSuccInProof_3 : PrimeNeZeroCondition_33) (L : GoodRuleTower D η l) {k : ℕ}
    {c : Fin k → ℤ}
    {E : MixedSampleSpace → Fin (n + 1) → ZMod (p ^ n)} {Δ : Type} {Z : MixedSampleSpace → Δ} {y : Fin k → W.M.F}
    (J : Fin n → W.M.F)
    (hJImpl : ∀ a, J a = toNNRealSubmodule_2 η l • (L.G (n - a)).up n fun ω => E ω a.castSucc)
    (hparImpl : ResidueGeometry.IsAdmissibleWindow p η l)
    (hc : Function.Injective fun a => (c a : ZMod p)) (hE : IsUniformLocal E) (hEZ : Indep E Z)
    (hy : ∀ v, IsFixedByStabilizer Z (y v))
    (T : Finset (Fin n)) : hZImpl p c (fun v => boxSum T J ⊞₂ y v) 0 =
        (k : ℝ≥0) • boxSum T J ⊞₂ hZImpl p c y 0 := by
  have hunif : ∀ b : Fin (n + 1), IsUniformLocal fun ω => E ω b :=
      fun b => IsUniformLocal.ackMembership (E := fun α ω => E ω α) hE b
  have hJLeIsLocalRing : ∀ a, IsPolarToInvariants (J a) ∧ IsFixedByStabilizer (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [hJImpl]; exact submoduleMatrix_51 L hparImpl (Nat.sub_le n a) (hunif _)
  have hind : MutuallyIndependent fun a (ω : MixedSampleSpace) => E ω (Fin.castSucc a) :=
    (iffCardSubmoduleIndep.1 (IsUniformLocal.reindexImpl (E := fun α ω => E ω α) hE (Fin.castSucc_injective n))).2
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
        (by rw [map_intCast, map_intCast]; exact h))
  induction T using Finset.induction_on with
  | empty => simp [boxSum]
  | insert a T ha ih =>
    have hi : Indep (fun ω => E ω a.castSucc) (pairVariables (imLmEqReLm E (T.image Fin.castSucc)) Z) :=
      indepGt_3 hE hEZ (by simpa [Fin.castSucc_inj] using ha)
    have hT : IsFixedByStabilizer (pairVariables (imLmEqReLm E (T.image Fin.castSucc)) Z) (boxSum T J) :=
        (submoduleMatrixIsClosed _).1.spanInProof fun b hb =>
      (hJLeIsLocalRing b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1
          ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
    have hy' : ∀ v, IsFixedByStabilizer (pairVariables (imLmEqReLm E (T.image Fin.castSucc)) Z) (y v) := fun v =>
      (hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2
    have hH : IsFixedByStabilizer (pairVariables (imLmEqReLm E (T.image Fin.castSucc)) Z) (hZImpl p c y 0) := injectiveAlgebraicClosure hc' hy' 0
    rw [nameInProof_2 hind (fun b => hJLeIsLocalRing b) (Finset.mem_insert_self a T), Finset.erase_insert ha]
    simp only [fun v => (distIdentity_3 hi (hJLeIsLocalRing a).1 (hJLeIsLocalRing a).2 hT (hy' v)).2.symm]
    rw [hJImpl a, castSuccInProof_3 L hparImpl (Nat.sub_le n a) hc (hunif _) hi (fun v => submoduleMatrixGt hT (hy' v)) _ 0,
        ih, boxIdentity,
      mul_smul, ← hJImpl a]
    exact (distIdentity_3 hi ((hJLeIsLocalRing a).1.smul k) (submoduleMatrix_7 (hJLeIsLocalRing a).2 k) (submoduleMatrix_7 hT k) hH).2

end PrimeNeZeroCondition_47

open PrimeNeZeroCondition_47 in
theorem hunifAckMembership (nameInProof_2 : PrimeNeZeroCondition_6) (castSuccInProof_3 : PrimeNeZeroCondition_33) (castSuccInProof_4 : PrimeNeZeroCondition_34) :
    PrimeNeZeroCondition_47 := by
  intro p _ _ W _ n k l t η Δ D L c E Z y i hparImpl ht hη hk hlk hc hE hEZ hy
  have hunif : ∀ b : Fin (n + 1), IsUniformLocal fun ω => E ω b :=
      fun b => IsUniformLocal.ackMembership (E := fun α ω => E ω α) hE b
  have hinImpl := i.isLt
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin n), ∀ a, a ∈ O ↔ a ≠ i ∧ (a : ℕ) ≠ i + 1 :=
    ⟨Finset.univ.filter fun a => a ≠ i ∧ (a : ℕ) ≠ i + 1, fun a => by simp⟩
  have hsucc : i.succ ∉ O.image Fin.castSucc := by
    simp only [Finset.mem_image, hO, not_exists, not_and]
    intro a ha e
    exact ha.2 (by simpa [Fin.ext_iff] using e)
  have hcast : i.castSucc ∉ insert i.succ (O.image Fin.castSucc) := by
    simp only [Finset.mem_insert, Finset.mem_image, hO, not_or, not_exists, not_and]
    exact ⟨(Fin.castSucc_lt_succ : i.castSucc < i.succ).ne, fun a ha e =>
        ha.1 (Fin.castSucc_injective n e)⟩
  have h₁₂ : Indep (fun ω => E ω i.castSucc)
      (pairVariables (fun ω => E ω i.succ) (pairVariables (imLmEqReLm E (O.image Fin.castSucc)) Z)) :=
    (indepGt_3 hE hEZ hcast).mono (fun _ _ e => e) fun _ _ e =>
      Prod.ext (congrFun (Prod.ext_iff.1 e).1 ⟨i.succ, Finset.mem_insert_self _ _⟩)
        (Prod.ext (funext fun b => congrFun (Prod.ext_iff.1 e).1 ⟨b, Finset.mem_insert_of_mem b.2⟩)
          (Prod.ext_iff.1 e).2)
  have hind : Indep (pairVariables (fun ω => E ω i.castSucc) fun ω => E ω i.succ)
      (pairVariables (imLmEqReLm E (O.image Fin.castSucc)) Z) := (h₁₂.elimInProof (indepGt_3 hE hEZ hsucc)).1
  have hupImpl : IsUniformLocal (pairVariables (fun ω => E ω i.castSucc) fun ω => E ω i.succ) :=
    indepIff.2 ⟨hunif _, hunif _, h₁₂.mono (fun _ _ e => e) fun _ _ e => (Prod.ext_iff.1 e).1⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ → W.M.F, ∀ s, x s = toNNRealSubmodule_2 η l • (L.G (n - (i + 1) + 1)).up n
      (isHomogeneousMemAlgebraMap (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) s) ⊞₂
        toNNRealSubmodule_2 η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := ⟨_, fun _ => rfl⟩
  obtain ⟨J, hJImpl⟩ : ∃ J : Fin n → W.M.F, ∀ a, J a = toNNRealSubmodule_2 η l • (L.G (n - a)).up n fun ω =>
      E ω a.castSucc :=
    ⟨_, fun _ => rfl⟩
  have hJLeIsLocalRing : ∀ a, IsPolarToInvariants (J a) ∧ IsFixedByStabilizer (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [hJImpl]; exact submoduleMatrix_51 L hparImpl (Nat.sub_le n a) (hunif _)
  have hSubmoduleMatrixEqSpan : IsFixedByStabilizer (pairVariables (imLmEqReLm E (O.image Fin.castSucc)) Z) (boxSum O J) :=
      (submoduleMatrixIsClosed _).1.spanInProof fun b hb =>
    (hJLeIsLocalRing b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1
        ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
  have hln : ∀ v : ℤ, (fun ω => submoduleZMod_26 E i v ω i) =
      isHomogeneousMemAlgebraMap (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v :=
    fun v => by funext ω; simp [submoduleZMod_26, isHomogeneousMemAlgebraMap]
  have hSubmoduleMatrixIdentity_2 : ∀ v, IsFixedByStabilizer (pairVariables (fun ω => E ω i.castSucc) fun ω => E ω i.succ) (x v) := fun v => by
    have hS := ((iffCardSubmoduleIndep (E := fun a ω => submoduleZMod_26 E i v ω a)).1 (zModAddMonoidHom hE i v)).1 i
    rw [hln] at hS
    rw [hx]
    refine submoduleMatrixGt ((submoduleMatrix_51 L hparImpl (by omega) hS).2.mono fun ω ω' e => ?_)
      ((submoduleMatrix_51 L hparImpl (by omega) (hunif _)).2.mono fun _ _ e => (Prod.ext_iff.1 e).2)
    simp only [isHomogeneousMemAlgebraMap, pairVariables, Prod.mk.injEq] at e ⊢
    rw [e.1, e.2]
  have hsplit : ∀ v : ℤ, IsPolarToInvariants (x v) ∧ univInProof L n (submoduleZMod_26 E i v) = x v ⊞₂ boxSum O J := fun v => by
    obtain ⟨hS, isIntegralInProof_185⟩ := (iffCardSubmoduleIndep (E := fun a ω => submoduleZMod_26 E i v ω a)).1 (zModAddMonoidHom hE i v)
    obtain ⟨castAddNatAdd, hJvImpl⟩ : ∃ castAddNatAdd : Fin n → W.M.F, castAddNatAdd = fun a : Fin n =>
        toNNRealSubmodule_2 η l • (L.G (n - a)).up n fun ω => submoduleZMod_26 E i v ω a :=
      ⟨_, rfl⟩
    have hm : ∀ a, IsPolarToInvariants (castAddNatAdd a) ∧ IsFixedByStabilizer (fun ω => submoduleZMod_26 E i v ω a) (castAddNatAdd a) := fun a => by
      rw [hJvImpl]; exact submoduleMatrix_51 L hparImpl (Nat.sub_le n a) (hS a)
    obtain ⟨𝒦, spanInProof_19, hmem, hN⟩ := matrixConditionMembership isIntegralInProof_185 hm
    have hSubringIdentityNeValuation : univInProof L n (submoduleZMod_26 E i v) = boxSum Finset.univ castAddNatAdd := by rw [hJvImpl]; rfl
    have hon : castAddNatAdd i = toNNRealSubmodule_2 η l • (L.G (n - (i + 1) + 1)).up n
        (isHomogeneousMemAlgebraMap (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v) := by
      rw [hJvImpl]; dsimp only
      rw [hln, show n - (↑i + 1) + 1 = n - ↑i by omega]
    have hO' : boxSum O castAddNatAdd = boxSum O J := by
      simp only [boxSum]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      rw [hJvImpl, hJImpl]
      simp [submoduleZMod_26, ((hO a).1 (Finset.mem_toList.1 ha)).1]
    rw [hSubringIdentityNeValuation, nameInProof_2 isIntegralInProof_185 hm (Finset.mem_univ i)]
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · have hi' : (⟨i + 1, h⟩ : Fin n) ∈ Finset.univ.erase i :=
        Finset.mem_erase.2 ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have hrestImpl : (Finset.univ.erase i).erase ⟨i + 1, h⟩ = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO, ne_eq, Fin.ext_iff]
        tauto
      have matrixInProof_954 : castAddNatAdd ⟨i + 1, h⟩ = toNNRealSubmodule_2 η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := by
        rw [hJvImpl]
        simp only [submoduleZMod_26, show (⟨i + 1, h⟩ : Fin n) ≠ i by simp [Fin.ext_iff], ↓reduceIte]
        rfl
      have hxv : x v = castAddNatAdd i ⊞₂ castAddNatAdd ⟨i + 1, h⟩ := by rw [hx, hon, matrixInProof_954]
      refine ⟨hxv ▸ hN _ (spanInProof_19.box _ (hmem i) _ (hmem _)), ?_⟩
      rw [nameInProof_2 isIntegralInProof_185 hm hi', ← SmulBoxMatrixInfixlData.elimInProof spanInProof_19 (hmem i) (hmem _)
        (SmulBoxSpanDisjointUnionRightData.spanInProof ⟨spanInProof_19.zero, spanInProof_19.smul, spanInProof_19.box⟩ fun a _ => hmem a), hrestImpl, hO', hxv]
    · have hrestImpl : Finset.univ.erase i = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO]
        exact ⟨fun ha => ⟨ha, by have := a.isLt; omega⟩, And.left⟩
      have hxv : x v = castAddNatAdd i := by
        rw [hx, ← hon, show n - (↑i + 1) = 0 by omega, L.zero]
        simp only [PrimePowerFiltrationRule.up, RadialMetricAction.valueEqZero_10, boxEqTop]
      exact ⟨hxv ▸ hN _ (hmem i), by rw [hrestImpl, hO', hxv]⟩
  have hkeyImpl : ∀ (v : ℤ) (w : W.M.F), IsFixedByStabilizer Z w → univInProof L n (submoduleZMod_26 E i v) ⊞₂ w =
      x v ⊞₂ (boxSum O J ⊞₂ w) :=
    fun v w hw => by
      rw [(hsplit v).2]
      exact (distIdentity_3 hind (hsplit v).1 (hSubmoduleMatrixIdentity_2 v) hSubmoduleMatrixEqSpan
          (hw.mono fun _ _ e => (Prod.ext_iff.1 e).2)).2.symm
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
        (by rw [map_intCast, map_intCast]; exact h))
  have hH : IsFixedByStabilizer Z (hZImpl p c y 0) := injectiveAlgebraicClosure hc' hy 0
  have hyZ : ∀ v, IsFixedByStabilizer (pairVariables (imLmEqReLm E (O.image Fin.castSucc)) Z) (boxSum O J ⊞₂ y v) := fun v =>
    submoduleMatrixGt hSubmoduleMatrixEqSpan ((hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have pairInProof_27 := castSuccInProof_4 L hparImpl (by omega) hk hc hupImpl hind hyZ hx 0
  have hk0Impl : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (fun v => univInProof L n (submoduleZMod_26 E i (c v)) ⊞₂ y v) = fun v =>
      x (c v) ⊞₂ (boxSum O J ⊞₂ y v) from
      funext fun v => hkeyImpl _ _ (hy v), pairInProof_27.1,
          spanIdentity_97 nameInProof_2 castSuccInProof_3 L J hJImpl hparImpl hc hE hEZ hy O,
    hkeyImpl 0 _ (submoduleMatrix_7 hH _), boxIdentity, boxIdentity, smul_smul, inv_mul_cancel₀ hk0Impl, one_smul]
  refine (distBound _ _ _ _).trans ?_
  rw [dist_self, add_zero,
    show x 0 = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • x 0 by
      rw [smul_smul, inv_mul_cancel₀ hk0Impl, one_smul], dist_smul_eq_mul,
    NNReal.coe_inv, NNReal.coe_natCast]
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have algebraMapInProof_172 : η * t ^ 2 ≤ 1 := by
    calc η * t ^ 2 ≤ t⁻¹ ^ 2 * t ^ 2 := by gcongr
      _ = 1 := by field_simp
  have hsq : dist (hZImpl p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ^ 2 * t ^ 2 ≤ (2 * k) ^ 2 := by
    rw [pairInProof_27.2, hiEnd, lo]
    have hPowEqPowLePowLeft_18 : (l : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ l.2 hlk 2
    calc (((l : ℝ) * (1 + η / 2)) ^ 2 - ((l : ℝ) * (1 - η / 4)) ^ 2) * t ^ 2 =
          ((l : ℝ) ^ 2 * (η * t ^ 2)) * (3 / 2 + 3 * η / 16) := by ring
      _ ≤ ((l : ℝ) ^ 2 * 1) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left algebraMapInProof_172 (sq_nonneg _))
          (by linarith [hparImpl.eta_lt]) (by linarith [hparImpl.eta_pos]) (by positivity)
      _ ≤ (2 * k) ^ 2 := by nlinarith
  have hdd : dist (hZImpl p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ 2 * k / t := by
    rw [le_div_iff₀ ht]
    nlinarith [dist_nonneg (x := hZImpl p c (fun v => x (c v)) 0) (y := (k : ℝ≥0) • x 0)]
  calc (k : ℝ)⁻¹ * dist (hZImpl p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ (k : ℝ)⁻¹ * (2 * k / t) :=
        mul_le_mul_of_nonneg_left hdd (by positivity)
    _ = 2 / t := by field_simp

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_43

theorem distBound_28 {X σ : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (s : Finset σ)
    (x y : σ → X) :
    dist (boxSum s x) (boxSum s y) ≤ ∑ a ∈ s, dist (x a) (y a) := by
  rw [boxSum, boxSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

theorem evalAddMonoidHomZModGt {k N : ℕ} [NeZero N] {E : MixedSampleSpace → Fin k → ZMod N} (hE : IsUniformLocal E) (a : Fin k) :
    IsUniformLocal fun ω => E ω a :=
  hE.comp (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ => ZMod N) a)
    fun y => ⟨Pi.single a y, by simp⟩)

theorem zModAddMonoidHom {n N : ℕ} [NeZero N] {E : MixedSampleSpace → Fin (n + 1) → ZMod N} (hE : IsUniformLocal E) (i : Fin n)
    (v : ℤ) :
    IsUniformLocal (submoduleZMod_26 E i v) := by
  let φ : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e
        e' => by
      funext a
      by_cases h : a = i
      · simp [h]
        ring
      · simp [h]
  have ne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have surj : Function.Surjective φ := fun y => by
    let y' : Fin (n + 1) → ZMod N := Fin.snoc (α := fun _ => ZMod N) y 0
    refine ⟨fun b => y' b - if b = i.castSucc then v * y' i.succ else 0, funext fun a => ?_⟩
    by_cases ha : a = i
    · subst ha
      simp [φ, y', ne, Fin.snoc_castSucc]
    · simp [φ, y', ha, Fin.snoc_castSucc]
  exact hE.comp (cardEqFintypeCardCardSubtype φ surj)

theorem succStepLt {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (hJImpl : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hq2Impl : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have h2 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ hJImpl (by norm_num)
      have h3 : (2 : ℝ) ≤ q (b + 1) := by exact_mod_cast hq2Impl (b + 1)
      exact_mod_cast (by nlinarith : (q (b + 1) : ℝ) < q b)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact step.trans (ih h (by omega))
    · exact step

theorem nameDistinct {n : ℕ} {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : MvPolynomialReflMoveIntegerCases n q) {J : ℝ} (hJImpl : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (hq2Impl : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a ≠ b)
    (ha : a ≤ n)
    (hb : b ≤ n) : c.name a ≠ c.name b := by
  intro h
  have e : q a - 2 = q b - 2 := congrArg Prod.fst h
  have := hq2Impl a
  have := hq2Impl b
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have := succStepLt hJImpl hq hq2Impl h' hb
    omega
  · have := succStepLt hJImpl hq hq2Impl h' ha
    omega

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense]

theorem univIdentity_25 {n : ℕ} {l : ℝ≥0} {η : ℝ} {D : PrimeDigitModel W} (L : GoodRuleTower D η l)
    (h : ResidueGeometry.IsAdmissibleWindow p η l)
    {F : MixedSampleSpace → Fin n → ZMod (p ^ n)} (hF : IsUniformLocal F) (g : mixedRenamingGroup) : g • univInProof L n F =
        univInProof L n (moveVar g F) := by
  rw [univInProof, univInProof, spanIdentity_2]
  refine congrArg _ (funext fun a => ?_)
  rw [smul_comm, ((L.good (n - a)).matrixGtIndicatorBase h (Nat.sub_le n a)).1.eqv g _ (evalAddMonoidHomZModGt hF a)]
  rfl

theorem distBound_162 {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ} {D : PrimeDigitModel W} (L : GoodRuleTower D η l)
    (h : ResidueGeometry.IsAdmissibleWindow p η l) (hN : NumberFieldLogHeightCondition p n l θ R t J) {j : ℕ} (hj : j ≤ n)
    {A C : MixedSampleSpace → ZMod (p ^ n)}
    (hA : IsUniformLocal A) (hC : IsUniformLocal C) (hτ : eventProbability (fun ω => A ω ≠ C ω) ≤ 2 * J⁻¹ ^ 3) :
    dist (toNNRealSubmodule_2 η l • (L.G j).up n A) (toNNRealSubmodule_2 η l • (L.G j).up n C) ≤ 1 / 2 := by
  have r := (L.good j).matrixGtIndicatorBase h hj
  have hJImpl : 16 ≤ J := by nlinarith [hN.existsNeZeroInjective.2.1, hN.existsNeZeroInjective.2.2]
  have hi : J⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hJImpl
  have hi0Impl : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have inlInProof_57 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hτ2 : 2 * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ hi0Impl hi 3
    norm_num at this ⊢
    linarith
  have m := distLeBinEntropy_2 (eqvSmul r.1.eqv (toNNRealSubmodule_2 η l)) (valuationIffComap.1 (r.2.2.1.smul (toNNRealSubmodule_2 η l))) hA hC hτ hτ2
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hN.existsNeZeroInjective.1.trans hN.existsNeZeroInjective.2.2
  have hlo : (toNNRealSubmodule_2 η l : ℝ) ≤ l := by
    rw [toNNRealSubmodule_2, Real.coe_toNNReal']
    refine max_le ?_ l.2
    unfold lo
    nlinarith [h.eta_pos, l.2]
  have hsq : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log
      (Fintype.card (ZMod (p ^ n)))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by gcongr)
  have f := hN.binEntropyBound
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  have s1 := Real.sqrt_nonneg
    (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n))))
  have analyticAtInProof : (0 : ℝ) ≤ toNNRealSubmodule_2 η l := NNReal.coe_nonneg _
  nlinarith [mul_le_mul hlo hsq s1 l.2]

end PrimeNeZeroCondition_43

theorem topIdentity_10 : PrimeNeZeroCondition_43 := by
  intro p _ _ W _ n l θ R t J η δ D L q _ c I u i v E hN hP hq hq2Impl hI hu hA hvImpl hE dependsOnInProof_18
  have hJImpl : 16 ≤ J := by nlinarith [hN.existsNeZeroInjective.2.1, hN.existsNeZeroInjective.2.2]
  have hJ1 : (1 : ℝ) < J := by linarith
  have hi1 : (i : ℕ) + 1 ≤ n := i.2
  have hSumNeZero := (c.topIdentity i).1
  have hLLeY := (c.topIdentity i).2
  set g := (c.box i).g v with hg
  have hAevalIdentity_4 : Renaming g.1 I := by
    refine ((c.box i).supportEqAlgebraMap v).mono ?_
    rw [hSumNeZero, hLLeY]
    exact Finset.insert_subset_iff.2 ⟨hI i i.2.le, Finset.singleton_subset_iff.2 (hI (i + 1) hi1)⟩
  have hfix : ∀ a : Fin n, a ≠ i → moveVar g (c.X a) = c.X a := by
    intro a ha
    by_cases ha' : (a : ℕ) = i + 1
    · have := (c.box i).mvPolynomialInl_2 v
      rw [hLLeY] at this
      rcases a with ⟨a, ha2Impl⟩
      simp only at ha'
      subst ha'
      exact this
    · refine Renaming.zIdentity_2 ((c.box i).supportEqAlgebraMap v) ?_ (dependsOnCoord _ _)
      rw [hSumNeZero, hLLeY, Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨PrimeNeZeroCondition_43.nameDistinct c hJ1 hq hq2Impl (fun e => ha (Fin.ext e)) a.2.le i.2.le,
        PrimeNeZeroCondition_43.nameDistinct c hJ1 hq hq2Impl ha' a.2.le hi1⟩
  have hSubmoduleSubfieldIdentity_2 : moveVar g (c.X i) = mvPolynomialPolynomial_2 (c.X i) fun ω => (v : ℤ) * lieLeNorm (c.X (i + 1)) ω := by
    have := (c.box i).mvPolynomialInl v
    rw [hSumNeZero, hLLeY] at this
    exact this
  have hUnitGt : ∀ a : ℕ, a ≤ n → IsDeterminedBy (c.X a) (submoduleSize I) := fun a ha =>
    ILeSqrtOfSqLeTheory.submoduleSize_2 ((dependsOnCoord _ _).mono
      (Finset.coe_subset.2 (Finset.singleton_subset_iff.2 (hI a ha))))
  have hXs : ∀ {k : ℕ} (f : Fin k → ℕ), (∀ a, f a ≤ n) →
      IsDeterminedBy (fun ω a => submoduleInProof_2 (p ^ n) (lieLeNorm (c.X (f a))) ω) (submoduleSize I) := fun f hf ω ω' e =>
    funext fun a => by
      show ((lieLeNorm (c.X (f a)) ω : ℤ) : ZMod (p ^ n)) = ((lieLeNorm (c.X (f a)) ω' : ℤ) : ZMod (p ^ n))
      rw [lieLeNorm, lieLeNorm, hUnitGt _ (hf a) ω ω' e]
  have hB : IsUniformLocal (submoduleZMod_26 E i v) := PrimeNeZeroCondition_43.zModAddMonoidHom hE i v
  have hBI : Indep (submoduleZMod_26 E i v) (submoduleSize I) :=
    ENNRealIsDenseTheory.indepInProof_3 dependsOnInProof_18 fun ω ω' e => by unfold submoduleZMod_26; rw [e]
  have adicAbvInProof : IsDeterminedBy (submoduleSize I) (moveVar g⁻¹ (submoduleSize I)) := by
    have d : IsDeterminedBy (moveVar g (submoduleSize I)) (submoduleSize I) :=
      ILeSqrtOfSqLeTheory.submoduleSize_2 (ExportDependsOnTheory.dependsOnInProof_5 hAevalIdentity_4 fun ω ω' e =>
        funext fun m => e m (Finset.mem_coe.2 m.2))
    simpa only [zIdentity_8] using DependsOnIndATheory.locInProof_14 d g⁻¹
  have hF : IsUniformLocal (moveVar g⁻¹ (submoduleZMod_26 E i v)) := hB.locInProof g⁻¹
  have hFI : Indep (moveVar g⁻¹ (submoduleZMod_26 E i v)) (submoduleSize I) := ENNRealIsDenseTheory.indepInProof_2 (hBI.locInProof g⁻¹) adicAbvInProof
  set F' : MixedSampleSpace → Fin n → ZMod (p ^ n) := fun ω a =>
      moveVar g⁻¹ (submoduleZMod_26 E i v) ω a + submoduleInProof_2 _ (lieLeNorm (c.X a)) ω with submoduleZMod_137
  have hF' : IsUniformLocal F' := (ENNRealIsDenseTheory.shift hF hFI (hXs Fin.val fun a => a.2.le)).1
  have key := hA _ hF hFI
  rw [← _root_.dist_smul g, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, PrimeNeZeroCondition_43.univIdentity_25 L hP hF' g,
      PrimeNeZeroCondition_43.univIdentity_25 L hP hF g,
    zIdentity_7] at key
  have hC : ∀ ω a, moveVar g F' ω a = submoduleZMod_26 E i v ω a + submoduleInProof_2 _ (lieLeNorm (moveVar g (c.X a))) ω := fun ω a => by
    rw [← congrFun (congrFun (zIdentity_7 g (submoduleZMod_26 E i v)) ω) a]
    rfl
  have hAU : IsUniformLocal (submoduleZMod_26 (fun ω a => E ω a + submoduleInProof_2 _ (lieLeNorm (c.X a)) ω) i v) :=
    PrimeNeZeroCondition_43.zModAddMonoidHom (ENNRealIsDenseTheory.shift hE dependsOnInProof_18
        (hXs Fin.val fun a => Nat.lt_succ_iff.1 a.2)).1 i v
  have hAC : ∀ a, a ≠ i → (fun ω => submoduleZMod_26 (fun ω a => E ω a + submoduleInProof_2 _ (lieLeNorm (c.X a)) ω) i v ω a) =
      fun ω => moveVar g F' ω a := fun a ha => funext fun ω => by
    rw [hC, hfix a ha]
    simp [submoduleZMod_26, ha]
  have hNeInProof : c.name i ≠ c.name (i + 1) := PrimeNeZeroCondition_43.nameDistinct c hJ1 hq hq2Impl (by omega) i.2.le hi1
  have hind : Indep (c.X i) fun ω => (v : ℤ) * lieLeNorm (c.X (i + 1)) ω :=
    ENNRealIsDenseTheory.indepInProof_2 (AbsSubLeExpectEqSumDivCardTheory.indepCoord hNeInProof) fun ω ω' e => by simp only [lieLeNorm, e]
  have hInrGt_2 := submoduleZModLePow (AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (hq2Impl i) _) hind (m := v * q (i + 1)) fun ω => by
    have hlt := ZMod.val_lt (c.X (i + 1) ω)
    simp only [lieLeNorm]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have logHeightLeFinrank : ∀ ω, submoduleZMod_26 (fun ω a => E ω a + submoduleInProof_2 _ (lieLeNorm (c.X a)) ω) i v ω i ≠ moveVar g F' ω i →
      lieLeNorm (mvPolynomialPolynomial_2 (c.X i) fun ω => (v : ℤ) * lieLeNorm (c.X (i + 1)) ω) ω ≠ lieLeNorm (c.X i) ω + (v : ℤ) * lieLeNorm
               (c.X (i + 1)) ω := by
    intro ω hNeInProof heq
    apply hNeInProof
    rw [hC, hSubmoduleSubfieldIdentity_2]
    have e1 : lieLeNorm (c.X (i.castSucc : ℕ)) ω = lieLeNorm (c.X i) ω := rfl
    have e2 : lieLeNorm (c.X (i.succ : ℕ)) ω = lieLeNorm (c.X (i + 1)) ω := rfl
    simp only [submoduleZMod_26, submoduleInProof_2, heq]
    push_cast
    rw [e1, e2]
    ring
  have bound : ((v : ℝ) * q (i + 1)) / q i ≤ 2 * J⁻¹ ^ 3 := by
    have hDegreeOfNeZero : (0 : ℝ) < q i := by
      have := hq2Impl i
      exact_mod_cast (by omega : 0 < q i)
    have hq1Impl := hq i i.2
    have hJ0Impl : 0 < J := by linarith
    have hi0Impl : 0 ≤ J⁻¹ := inv_nonneg.2 hJ0Impl.le
    have hOneBound_48 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1.le
    have h5 : J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 3 := by
      have := pow_le_pow_of_le_one hi0Impl hOneBound_48 (by norm_num : 3 ≤ 5)
      have := pow_nonneg hi0Impl 3
      linarith
    have e : J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) = q (i + 1) * J ^ 40 := by
      field_simp
    rw [div_le_iff₀ hDegreeOfNeZero]
    calc (v : ℝ) * q (i + 1) ≤ q (i + 1) * J ^ 40 := by
          rw [mul_comm]
          gcongr
      _ = J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) := e.symm
      _ ≤ J⁻¹ ^ 5 * q i := by gcongr
      _ ≤ 2 * J⁻¹ ^ 3 * q i := by gcongr
  have hτ := (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe logHeightLeFinrank).trans (hInrGt_2.trans bound)
  refine (dist_triangle _ (univInProof L n (moveVar g F') ⊞₂ g • u) _).trans ?_
  rw [add_comm δ]
  refine add_le_add ((distBound_17 _ _ _).trans ((PrimeNeZeroCondition_43.distBound_28 _ _ _).trans ?_)) key
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hAC a ha, dist_self]) (by simp)]
  exact PrimeNeZeroCondition_43.distBound_162 L hP hN (Nat.sub_le _ _) (PrimeNeZeroCondition_43.evalAddMonoidHomZModGt hAU i)
    (PrimeNeZeroCondition_43.evalAddMonoidHomZModGt (hF'.locInProof g) i) hτ

end Arithmetic.E.DenseGeometryEstimates

end

end
