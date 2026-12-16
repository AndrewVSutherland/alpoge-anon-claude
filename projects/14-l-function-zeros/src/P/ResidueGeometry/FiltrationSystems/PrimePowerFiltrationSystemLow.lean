module
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.LowLam
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}
namespace PrimePowerFiltrationSystem
variable (S : PrimePowerFiltrationSystem D)

def aevalNeIdeal (γ : ℝ → ℝ≥0) (n : ℕ) (a : Fin n → ℝ≥0) : PrimePowerFiltrationRule W n := fun E =>
  boxSum Finset.univ fun j : Fin n => a j • S.G γ n (j + 1) E

variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}

theorem valueEqZero_95 (γ : ℝ → ℝ≥0) (E : MixedSampleSpace → ZMod (p ^ n)) : S.aevalNeIdeal γ n 0 E = 0 :=
  spanEqZero_3 fun _ _ => RadialMetricAction.zero_smul' _

theorem spanIdentityMulSmulEq (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : MixedSampleSpace → ZMod (p ^ n)) :
    S.aevalNeIdeal γ n (t • a) E = t • S.aevalNeIdeal γ n a E := by
  rw [aevalNeIdeal, aevalNeIdeal, spanIdentity_3]
  exact spanIdentity fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem coneInProof_11 (hγ : IsWindowRangeWeight p γ) {j : ℕ} (hj : j ≤ n) (E : MixedSampleSpace → ZMod (p ^ n)) :
    Cone (S.rangeEqTop n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem wittVectorMemAdd (hγ : IsWindowRangeWeight p γ) (t : ℝ≥0) (j : Fin n) (E : MixedSampleSpace → ZMod (p ^ n)) :
    Cone (S.rangeEqTop n E) (t • S.G γ n (j + 1) E) :=
  .smul t (S.coneInProof_11 hγ j.2 E)

theorem coneInProof_10 (E : MixedSampleSpace → ZMod (p ^ n)) : Cone (S.rangeEqTop n E) (entropyFiltration W E) :=
  .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem coneInProof_12 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal E) (a : Fin n → ℝ≥0) :
    Cone (S.rangeEqTop n E) (S.aevalNeIdeal γ n a E) :=
  (S.coneMatrixCondition hE).1.spanMembership fun j _ => S.wittVectorMemAdd hγ (a j) j E

theorem addIdentity_119 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal E) (a b : Fin n → ℝ≥0) :
    S.aevalNeIdeal γ n (a + b) E = S.aevalNeIdeal γ n a E ⊞₂ S.aevalNeIdeal γ n b E := by
  have flat := (S.coneMatrixCondition (n := n) hE).1
  have m := fun c j => S.wittVectorMemAdd hγ c j E
  rw [aevalNeIdeal, aevalNeIdeal, aevalNeIdeal, ← flat.spanIdentity_5 (fun j _ => m (a j) j) fun j _ => m (b j) j]
  refine spanIdentity fun j _ => flat.ext (m _ j) (flat.box _ (m _ j) _ (m _ j)) fun z hz => ?_
  rw [flat.add _ (m _ j) _ (m _ j) z hz, matrixIdentity_2, matrixIdentity_2, matrixIdentity_2, Pi.add_apply,
    NNReal.coe_add, add_mul]

theorem addIdentity_106 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal E) {a : Fin n → ℝ≥0} (j : Fin n)
    (ha : ∀ j' ≠ j, a j' = 0) : S.aevalNeIdeal γ n a E = a j • S.G γ n (j + 1) E :=
  (S.coneMatrixCondition hE).1.spanIdentity_9 (Finset.mem_univ j) (S.wittVectorMemAdd hγ _ j E) fun j' _ e => by
    rw [ha j' e, RadialMetricAction.zero_smul']

theorem matrixEqMin_9 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (hE : IsUniformLocal E) (a b : Fin n → ℝ≥0) :
    conePairing (S.aevalNeIdeal γ n a E) (S.aevalNeIdeal γ' n b E) =
      ∑ j : Fin n, ∑ j' : Fin n, (a j : ℝ) * ((min (j : ℕ) j' + 1) * weightInner p γ γ') * b j' := by
  rw [aevalNeIdeal, aevalNeIdeal, (S.coneMatrixCondition hE).1.matrixIdentity_76 (fun j _ => S.wittVectorMemAdd hγ (a j) j E)
    fun j _ => S.wittVectorMemAdd hγ' (b j) j E]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [matrixIdentity_4, matrixIdentity_2, S.gram γ γ' n _ _ E hγ hγ' j.2 j'.2 hE, Nat.succ_min_succ]
  push_cast
  ring

theorem matrixIdentity_307 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal E) (a : Fin n → ℝ≥0) :
    conePairing (S.aevalNeIdeal γ n a E) (entropyFiltration W E) = Ultralimits.eNNRealLeMetric n (weightMass p γ) a := by
  rw [matrixIdentity, aevalNeIdeal, (S.coneMatrixCondition hE).1.matrixBound_2 (S.coneInProof_10 E) fun j _ => S.wittVectorMemAdd hγ (a j) j E,
    Ultralimits.eNNRealLeMetric]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matrixIdentity_2, S.matrixEqMul_2 hγ j.2 hE]
  push_cast
  ring

theorem eqvSpanIdentity_2 (hγ : IsWindowRangeWeight p γ) (a : Fin n → ℝ≥0) : IsCenteredEquivariant (S.aevalNeIdeal γ n a) where
  eqv g E hE := by
    rw [aevalNeIdeal, aevalNeIdeal, spanIdentity_2]
    exact spanIdentity fun j _ => ((S.eqvReflSubmoduleMatrix hγ j.2).eqv.smul (a j)) g E hE
  isCentered E hE := ((S.coneMatrixCondition hE).2 _ (S.coneInProof_12 hγ hE a)).1

theorem mulIdentity_272 (hγ : IsWindowRangeWeight p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : IsUniformLocal E) :
    S.aevalNeIdeal γ n a (fun ω => β * E ω) = S.aevalNeIdeal γ n a E := by
  simp only [aevalNeIdeal]
  exact spanIdentity fun j _ => by rw [S.mulIdentity_30 hγ j.2 β hE]

private theorem shiftElimEq {E E' : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.rangeEqTop n E) x) (hx' : Cone (S.rangeEqTop n E) x') (hy : Cone (S.rangeEqTop n E') y)
    (hy' : Cone (S.rangeEqTop n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hE
  have c := (S.coneMatrixCondition h₁).2
  have c' := (S.coneMatrixCondition h₂).2
  exact (distIdentity_2 ind (c x hx).1 (c x' hx').1 (c _ (hx.box hx')).1 (c x hx).2 (c x' hx').2
    (c' y hy).2 (c' y' hy').2).2.2.symm

private theorem addBound_27 (hγ : IsWindowRangeWeight p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : IsDenseHjTheory.LeShift χ (S.aevalNeIdeal γ n a) (S.aevalNeIdeal γ n b))
    (s' : IsDenseHjTheory.LeShift χ (S.aevalNeIdeal γ n a') (S.aevalNeIdeal γ n b')) :
    IsDenseHjTheory.LeShift χ (S.aevalNeIdeal γ n (a + a')) (S.aevalNeIdeal γ n (b + b')) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hE
  have hs := IsDenseHjTheory.addGt_4 hE χ
  have h₃ := (indepIff.1 hs).1
  have m := fun {E : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal E) => S.coneInProof_12 hγ h
  rw [S.addIdentity_119 hγ h₃ a a', S.addIdentity_119 hγ h₂ b b', S.addIdentity_119 hγ h₁ a a',
    S.shiftElimEq hs (m h₃ a) (m h₃ a') (m h₂ b) (m h₂ b'),
    S.shiftElimEq hE (m h₁ a) (m h₁ a') (m h₂ b) (m h₂ b'),
    s E E' hE, s' E E' hE]

theorem submoduleInProof_261 (hγ : IsWindowRangeWeight p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ m, Ultralimits.subMembership a m ≤ Ultralimits.subMembership b m) :
    IsDenseHjTheory.LeShift χ (S.aevalNeIdeal γ n a) (S.aevalNeIdeal γ n b) := by
  classical
  let P := fun (A B : Unit × Fin n → ℝ≥0) =>
    IsDenseHjTheory.LeShift χ (S.aevalNeIdeal γ n fun j => A ((), j)) (S.aevalNeIdeal γ n fun j => B ((), j))
  have one : ∀ (j : Fin n) (t : ℝ≥0) E, IsUniformLocal E →
      S.aevalNeIdeal γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
        t • S.G γ n (j + 1) E :=
    fun j t E hE => by
      rw [S.addIdentity_106 hγ hE j fun k hk =>
          Pi.single_eq_of_ne (fun e => hk (congrArg Prod.snd e)) _,
        Pi.single_eq_same]
  exact IsDenseHjTheory.sizeStrongInductionOn (P := P) 0 (A := fun q => a q.2) (B := fun q => b q.2)
    (fun _ _ _ _ s s' => S.addBound_27 hγ s s')
    (fun B E E' _ => by
      change S.aevalNeIdeal γ n 0 _ ⊞₂ _ = S.aevalNeIdeal γ n 0 _ ⊞₂ _
      rw [S.valueEqZero_95, S.valueEqZero_95])
    (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
    (fun _ j j' t h => by
      simpa using (((S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simp; omega)).mul χ).smul t).congr
        (one j t) (one j' t))
    fun _ m => hab m

theorem lamGt_8 (hγ : IsWindowRangeWeight p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    Le (S.aevalNeIdeal γ n a) fun E => (lam * ∑ j, a j) • entropyFiltration W E := by
  classical
  rcases n with _ | n
  · intro E E' _
    rw [Subsingleton.elim a 0, S.valueEqZero_95, S.valueEqZero_95]
  set c := ∑ j, a j
  let b : Fin (n + 1) → ℝ≥0 := Pi.single (Fin.last n) c
  have hab : ∀ m, Ultralimits.subMembership a m ≤ Ultralimits.subMembership b m := fun m => by
    unfold Ultralimits.subMembership
    rcases le_or_gt m n with hm | hm
    · rw [Finset.sum_eq_single (f := fun j : Fin (n + 1) => if m ≤ (j : ℕ) then b j else 0)
        (Fin.last n)
        (fun j _ hj => by simp [b, Pi.single_eq_of_ne hj]) (by simp)]
      simpa [b, hm] using Finset.sum_le_sum fun j _ => (by split_ifs <;> simp : _ ≤ a j)
    · exact (Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun h => absurd h (by omega)).trans_le
        zero_le
  have le₁ : Le (S.aevalNeIdeal γ (n + 1) a) fun E => c • S.G γ (n + 1) (n + 1) E :=
    IsDenseHjTheory.submoduleIff_11.1 ((S.submoduleInProof_261 hγ 1 hab).congr (fun _ _ => rfl) fun E hE => by
      rw [S.addIdentity_106 hγ hE (Fin.last n) fun j hj => Pi.single_eq_of_ne hj _]
      simp [b])
  have eqvRefl : IsCenteredEquivariant fun E => c • S.G γ (n + 1) (n + 1) E :=
    ⟨(S.eqvReflSubmoduleMatrix hγ le_rfl).eqv.smul c,
      fun E hE => ((S.coneMatrixCondition hE).2 _ (.smul c (S.coneInProof_11 hγ le_rfl E))).1⟩
  have hz : (fun E : MixedSampleSpace → ZMod (p ^ (n + 1)) => (lam * c) • entropyFiltration W E) = fun E => c • lam • entropyFiltration W E :=
    funext fun E => by rw [mul_comm, mul_smul]
  rw [hz]
  exact ResidueGeometry.Le.trans (S.eqvSpanIdentity_2 hγ a).eqv eqvRefl ((eqvSubmodule.smul lam).smul c) le₁
    (IsDenseHjTheory.submoduleIff_11.1 ((IsDenseHjTheory.submoduleIff_11.2 (S.lamGt_2 hγ le le_rfl)).smul c))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem lowInProof_2 (hγ : IsWindowRangeWeight p γ) (j i : ℕ) : IsBoundedWeight p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, IsWindowRangeWeight.aevalIff.1]

theorem matrixGe (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedWeight p (δ i)) ∧
      IsAsymptotic (truncEntropySum W n E) (S.aevalNeIdeal γ n a E) (digitFiltration D n δ E) := by
  let R := fun x y : W.M.F => ∃ j ≤ n, x = S.G γ n j E ∧ y = digitFiltration D n (low γ j) E
  obtain ⟨E', -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeIdentity ind.symm
  obtain ⟨topInProof, -, -, comapBound, -⟩ := matrixSpanRange (D := D) hE hB
  have G : FlatComapBoundMemSpanData (truncEntropySum W n E) (spanRange_15 W n B E) (IsDenseHjTheory.spanRange_7 D E) R := by
    refine ⟨topInProof, IsDenseHjTheory.spanRange_9 hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact comapBound δ hδ
    · rintro x y ⟨j, -, -, rfl⟩
      exact ⟨_, lowInProof_2 hγ j, rfl⟩
    · rintro x y ⟨j, hj, rfl, rfl⟩
      exact S.matrixGt_6 hγ hj hE
    · rintro x y x' y' ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      have term : ∀ i, ∫ μ, (low γ j i μ * low γ j' i μ : ℝ) ∂logMeasure p =
          if i < min j j' then weightInner p γ γ else 0 := fun i => by
        by_cases h : i < j <;> by_cases h' : i < j' <;> simp [low, h, h', weightInner, lt_min_iff]
      rw [(spanRangeIdentity (lowInProof_2 hγ j) (lowInProof_2 hγ j') 1 hE).2.2,
        D.measureIdentity_2 (by have := S.seven_le; omega),
        Finset.sum_congr rfl fun i _ => term i,
        ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi =>
          ite_eq_right (Finset.mem_range.not.1 hi),
        Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span R (S.aevalNeIdeal γ n a E)
      (boxSum Finset.univ fun j : Fin n => a j • digitFiltration D n (low γ (j + 1)) E) :=
    Span.spanInProof fun j _ => .smul _ (.gen ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.submoduleSystemMembership span
  exact ⟨δ, hδ, e ▸ G.genRefl span⟩

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
