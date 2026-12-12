import Target

namespace CrimBridge

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

/-- The positive rows of a nonincreasing quadruple. -/
private def p4 (a b c d : ℕ) : List ℕ :=
  [a, b, c, d].filter (fun x => x ≠ 0)

private theorem row_membership (a b c d : ℕ) (q : List ℕ)
    (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) :
    q ∈ (List.range (p4 a b c d).length).map (fun i => (p4 a b c d).eraseIdx i) ↔
      (0 < a ∧ q = p4 b c d 0) ∨ (0 < b ∧ q = p4 a c d 0) ∨
      (0 < c ∧ q = p4 a b d 0) ∨ (0 < d ∧ q = p4 a b c 0) := by
  by_cases ha : a = 0
  · have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    have hd : d = 0 := by omega
    simp [ha, hb, hc, hd, p4]
  by_cases hb : b = 0
  · have hc : c = 0 := by omega
    have hd : d = 0 := by omega
    simp [ha, hb, hc, hd, p4, List.range_succ, Nat.pos_iff_ne_zero]
  by_cases hc : c = 0
  · have hd : d = 0 := by omega
    simp [ha, hb, hc, hd, p4, List.range_succ, Nat.pos_iff_ne_zero, or_comm]
  by_cases hd : d = 0
  · simp [ha, hb, hc, hd, p4, List.range_succ, Nat.pos_iff_ne_zero, or_comm]
  · simp [ha, hb, hc, hd, p4, List.range_succ, Nat.pos_iff_ne_zero, or_comm]

private theorem col_filter (l : List ℕ) (j : ℕ) :
    crimColDel (l.filter (fun x => x ≠ 0)) j = crimColDel l j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = 0
    · subst a
      simpa [crimColDel, show (if j ≤ 0 then (0 : ℕ) - 1 else 0) = 0 by split <;> rfl]
        using ih
    · rw [List.filter_cons_of_pos (p := fun x => decide (x ≠ 0)) (decide_eq_true h)]
      simp only [crimColDel, List.map_cons, List.filter_cons]
      rw [show ((l.filter (fun x => x ≠ 0)).map (fun x => if j ≤ x then x - 1 else x)).filter
        (fun x => decide (x ≠ 0)) = (l.map (fun x => if j ≤ x then x - 1 else x)).filter
        (fun x => decide (x ≠ 0)) from ih]

private theorem width (a b c d : ℕ) (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) :
    (p4 a b c d).foldr max 0 = a := by
  have fold_filter (l : List ℕ) : (l.filter (fun x => x ≠ 0)).foldr max 0 = l.foldr max 0 := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases hx : x = 0
      · rw [List.filter_cons_of_neg (p := fun y => decide (y ≠ 0)) (by simp [hx]), ih]
        simp [hx]
      · rw [List.filter_cons_of_pos (p := fun y => decide (y ≠ 0)) (decide_eq_true hx)]
        rw [List.foldr_cons, List.foldr_cons, ih]
  calc
    _ = [a, b, c, d].foldr max 0 := fold_filter _
    _ = a := by simp [max_eq_left hdc, max_eq_left hcb, max_eq_left hba]

private theorem col_membership (a b c d : ℕ) (q : List ℕ)
    (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) :
    q ∈ (List.range' 1 ((p4 a b c d).foldr max 0)).map (crimColDel (p4 a b c d)) ↔
      (b < a ∧ q = p4 (a - 1) b c d) ∨
      (c < b ∧ q = p4 (a - 1) (b - 1) c d) ∨
      (d < c ∧ q = p4 (a - 1) (b - 1) (c - 1) d) ∨
      (0 < d ∧ q = p4 (a - 1) (b - 1) (c - 1) (d - 1)) := by
  rw [width a b c d hba hcb hdc]
  simp only [List.mem_map, List.mem_range', Nat.one_mul]
  have col (j : ℕ) : crimColDel (p4 a b c d) j =
      p4 (if j ≤ a then a - 1 else a) (if j ≤ b then b - 1 else b)
        (if j ≤ c then c - 1 else c) (if j ≤ d then d - 1 else d) :=
    col_filter [a, b, c, d] j
  constructor
  · rintro ⟨j, ⟨hj, hja⟩, rfl⟩
    have hja' : j ≤ a := by omega
    rw [col]
    by_cases hjb : j ≤ b
    · by_cases hjc : j ≤ c
      · by_cases hjd : j ≤ d
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by simp [hja', hjb, hjc, hjd]⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by simp [hja', hjb, hjc, hjd]⟩))
      · exact Or.inr (Or.inl ⟨by omega, by simp [hja', hjb, hjc, show ¬ j ≤ d by omega]⟩)
    · exact Or.inl ⟨by omega, by simp [hja', hjb, show ¬ j ≤ c by omega, show ¬ j ≤ d by omega]⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨b + 1, ⟨b, by omega, by omega⟩, ?_⟩
      rw [col]
      simp [show b + 1 ≤ a by omega, show ¬ b + 1 ≤ c by omega, show ¬ b + 1 ≤ d by omega]
    · refine ⟨c + 1, ⟨c, by omega, by omega⟩, ?_⟩
      rw [col]
      simp [show c + 1 ≤ a by omega, show c + 1 ≤ b by omega, show ¬ c + 1 ≤ d by omega]
    · refine ⟨d + 1, ⟨d, by omega, by omega⟩, ?_⟩
      rw [col]
      simp [show d + 1 ≤ a by omega, show d + 1 ≤ b by omega, show d + 1 ≤ c by omega]
    · refine ⟨1, ⟨0, by omega, by omega⟩, ?_⟩
      rw [col]
      simp [show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≤ c by omega, show 1 ≤ d by omega]

private def Next (a b c d e f g h : ℕ) : Prop :=
  (0 < a ∧ (e, f, g, h) = (b, c, d, 0)) ∨
  (0 < b ∧ (e, f, g, h) = (a, c, d, 0)) ∨
  (0 < c ∧ (e, f, g, h) = (a, b, d, 0)) ∨
  (0 < d ∧ (e, f, g, h) = (a, b, c, 0)) ∨
  (b < a ∧ (e, f, g, h) = (a - 1, b, c, d)) ∨
  (c < b ∧ (e, f, g, h) = (a - 1, b - 1, c, d)) ∨
  (d < c ∧ (e, f, g, h) = (a - 1, b - 1, c - 1, d)) ∨
  (0 < d ∧ (e, f, g, h) = (a - 1, b - 1, c - 1, d - 1))

private theorem followers (a b c d : ℕ) (q : List ℕ)
    (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) :
    q ∈ crimFollowers (p4 a b c d) ↔
      ∃ e f g h : ℕ, Next a b c d e f g h ∧ q = p4 e f g h := by
  simp only [crimFollowers, List.mem_append, row_membership _ _ _ _ _ hba hcb hdc,
    col_membership _ _ _ _ _ hba hcb hdc]
  constructor
  · rintro ((⟨ha, rfl⟩ | ⟨hb, rfl⟩ | ⟨hc, rfl⟩ | ⟨hd, rfl⟩) |
      (⟨ha, rfl⟩ | ⟨hb, rfl⟩ | ⟨hc, rfl⟩ | ⟨hd, rfl⟩))
    · exact ⟨b, c, d, 0, Or.inl ⟨ha, rfl⟩, rfl⟩
    · exact ⟨a, c, d, 0, Or.inr (Or.inl ⟨hb, rfl⟩), rfl⟩
    · exact ⟨a, b, d, 0, Or.inr (Or.inr (Or.inl ⟨hc, rfl⟩)), rfl⟩
    · exact ⟨a, b, c, 0, Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, rfl⟩))), rfl⟩
    · exact ⟨a - 1, b, c, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, rfl⟩)))), rfl⟩
    · exact ⟨a - 1, b - 1, c, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, rfl⟩))))), rfl⟩
    · exact ⟨a - 1, b - 1, c - 1, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, rfl⟩)))))), rfl⟩
    · exact ⟨a - 1, b - 1, c - 1, d - 1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hd, rfl⟩))))))), rfl⟩
  · rintro ⟨e, f, g, h, hm, rfl⟩
    simp only [Next, Prod.mk.injEq] at hm
    rcases hm with hm | hm | hm | hm | hm | hm | hm | hm
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inl (Or.inl ⟨hlegal, rfl⟩)
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inl (Or.inr (Or.inl ⟨hlegal, rfl⟩))
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hlegal, rfl⟩)))
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inl (Or.inr (Or.inr (Or.inr (⟨hlegal, rfl⟩))))
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inr (Or.inl ⟨hlegal, rfl⟩)
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inr (Or.inr (Or.inl ⟨hlegal, rfl⟩))
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hlegal, rfl⟩)))
    · obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm
      exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hlegal, rfl⟩))))

private theorem next_bounds {a b c d e f g h : ℕ} (hba : b ≤ a) (hcb : c ≤ b)
    (hdc : d ≤ c) (hm : Next a b c d e f g h) :
    f ≤ e ∧ g ≤ f ∧ h ≤ g ∧ e + f + g + h < a + b + c + d := by
  simp only [Next, Prod.mk.injEq] at hm
  omega

private theorem sum_p4 (a b c d : ℕ) : (p4 a b c d).sum = a + b + c + d := by
  have sum_filter (l : List ℕ) : (l.filter (fun x => x ≠ 0)).sum = l.sum := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases hx : x = 0
      · rw [List.filter_cons_of_neg (p := fun y => decide (y ≠ 0)) (by simp [hx]), ih]
        simp [hx]
      · rw [List.filter_cons_of_pos (p := fun y => decide (y ≠ 0)) (decide_eq_true hx)]
        rw [List.sum_cons, List.sum_cons, ih]
  unfold p4
  rw [sum_filter]
  simp [Nat.add_assoc]

private def Four (a b c d : ℕ) : Prop :=
  a % 2 = 0 ∧
    ((2 ≤ d ∧ ¬ (b % 2 = 1 ∧ c % 2 = 1)) ∨
    (d = 1 ∧ c = 1 ∧ (b = 1 ∨ b % 2 = 0)) ∨
    (d = 1 ∧ c = 2 ∧ (3 ≤ b ∨ a = 2)) ∨
    (d = 1 ∧ 3 ≤ c ∧ b % 2 = 1))

private def Candidate (a b c d : ℕ) : Prop :=
  a = 0 ∨
  (0 < b ∧ c = 0 ∧ a % 2 = 0) ∨
  (0 < c ∧ d = 0 ∧ 1 < a ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (1 < c ∨ b = 1)) ∨
  (0 < d ∧ Four a b c d)

private theorem no_candidate_move {a b c d e f g h : ℕ}
    (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) (hcand : Candidate a b c d)
    (hm : Next a b c d e f g h) : ¬ Candidate e f g h := by
  simp only [Next, Prod.mk.injEq] at hm
  rcases hm with hm | hm | hm | hm | hm | hm | hm | hm <;>
    obtain ⟨hlegal, rfl, rfl, rfl, rfl⟩ := hm <;>
    unfold Candidate Four at * <;> omega

/-- The winning moves from Ma and Zhang’s manuscript, grouped by row count. -/
private theorem has_candidate_move {a b c d : ℕ}
    (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) (hcand : ¬ Candidate a b c d) :
    ∃ e f g h, Next a b c d e f g h ∧ Candidate e f g h := by
  have row₁ (ha : 0 < a) (h : Candidate b c d 0) :
      ∃ e f g h, Next a b c d e f g h ∧ Candidate e f g h :=
    ⟨b, c, d, 0, Or.inl ⟨ha, rfl⟩, h⟩
  have row₂ (hb : 0 < b) (h : Candidate a c d 0) :
      ∃ e f g h, Next a b c d e f g h ∧ Candidate e f g h :=
    ⟨a, c, d, 0, Or.inr (Or.inl ⟨hb, rfl⟩), h⟩
  have row₄ (hd : 0 < d) (h : Candidate a b c 0) :
      ∃ e f g h, Next a b c d e f g h ∧ Candidate e f g h :=
    ⟨a, b, c, 0, Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, rfl⟩))), h⟩
  have col₁ (hgap : b < a) (h : Candidate (a - 1) b c d) :
      ∃ e f g h, Next a b c d e f g h ∧ Candidate e f g h :=
    ⟨a - 1, b, c, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hgap, rfl⟩)))), h⟩
  have col₂ (hgap : c < b) (h : Candidate (a - 1) (b - 1) c d) :
      ∃ e f g h, Next a b c d e f g h ∧ Candidate e f g h :=
    ⟨a - 1, b - 1, c, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hgap, rfl⟩))))), h⟩
  have col₃ (hgap : d < c) (h : Candidate (a - 1) (b - 1) (c - 1) d) :
      ∃ e f g h, Next a b c d e f g h ∧ Candidate e f g h :=
    ⟨a - 1, b - 1, c - 1, d, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hgap, rfl⟩)))))), h⟩
  have col₄ (hd : 0 < d) (h : Candidate (a - 1) (b - 1) (c - 1) (d - 1)) :
      ∃ e f g h, Next a b c d e f g h ∧ Candidate e f g h :=
    ⟨a - 1, b - 1, c - 1, d - 1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hd, rfl⟩))))))), h⟩
  by_cases hd : d = 0
  · by_cases hc : c = 0
    · by_cases hb : b = 0
      · refine row₁ ?_ ?_ <;> clear row₁ row₂ row₄ col₁ col₂ col₃ col₄ <;>
          simp_all only [Candidate, Four, Nat.not_lt_zero, Nat.zero_sub, Nat.sub_zero,
            Nat.zero_mod, zero_ne_one, false_and, or_false, and_true, true_and,
            or_true, false_or, not_true_eq_false, not_false_eq_true] <;> omega
      · by_cases ha : a = 1
        · exact col₂ (by omega) (Or.inl (by omega))
        · by_cases hab : b < a
          · refine col₁ ?_ ?_ <;> clear row₁ row₂ row₄ col₁ col₂ col₃ col₄ <;>
          simp_all only [Candidate, Four, Nat.not_lt_zero, Nat.zero_sub, Nat.sub_zero,
            Nat.zero_mod, zero_ne_one, false_and, or_false, and_true, true_and,
            or_true, false_or, not_true_eq_false, not_false_eq_true] <;> omega
          · refine col₂ ?_ ?_ <;> clear row₁ row₂ row₄ col₁ col₂ col₃ col₄ <;>
          simp_all only [Candidate, Four, Nat.not_lt_zero, Nat.zero_sub, Nat.sub_zero,
            Nat.zero_mod, zero_ne_one, false_and, or_false, and_true, true_and,
            or_true, false_or, not_true_eq_false, not_false_eq_true] <;> omega
    · by_cases ha : a % 2 = 0
      · refine row₂ ?_ ?_ <;> clear row₁ row₂ row₄ col₁ col₂ col₃ col₄ <;>
          simp_all only [Candidate, Four, Nat.not_lt_zero, Nat.zero_sub, Nat.sub_zero,
            Nat.zero_mod, zero_ne_one, false_and, or_false, and_true, true_and,
            or_true, false_or, not_true_eq_false, not_false_eq_true] <;> omega
      · by_cases hb : b % 2 = 0
        · refine row₁ ?_ ?_ <;> clear row₁ row₂ row₄ col₁ col₂ col₃ col₄ <;>
          simp_all only [Candidate, Four, Nat.not_lt_zero, Nat.zero_sub, Nat.sub_zero,
            Nat.zero_mod, zero_ne_one, false_and, or_false, and_true, true_and,
            or_true, false_or, not_true_eq_false, not_false_eq_true] <;> omega
        · refine col₃ ?_ ?_ <;> clear row₁ row₂ row₄ col₁ col₂ col₃ col₄ <;>
          simp_all only [Candidate, Four, Nat.not_lt_zero, Nat.zero_sub, Nat.sub_zero,
            Nat.zero_mod, zero_ne_one, false_and, or_false, and_true, true_and,
            or_true, false_or, not_true_eq_false, not_false_eq_true] <;> omega
  · by_cases ha : a % 2 = 0
    · by_cases hdd : 1 < d
      · have hpar : b % 2 = 1 ∧ c % 2 = 1 := by
          by_contra hn
          exact hcand (Or.inr (Or.inr (Or.inr ⟨by omega, ha, Or.inl ⟨by omega, hn⟩⟩)))
        exact row₁ (by omega)
          (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, by omega, hpar.1, hpar.2, Or.inl hdd⟩)))
      · by_cases hc : c = 1
        · refine row₁ ?_ ?_ <;> clear row₁ row₂ row₄ col₁ col₂ col₃ col₄ <;>
          simp_all only [Candidate, Four, Nat.not_lt_zero, Nat.zero_sub, Nat.sub_zero,
            Nat.zero_mod, zero_ne_one, false_and, or_false, and_true, true_and,
            or_true, false_or, not_true_eq_false, not_false_eq_true] <;> omega
        · refine col₄ ?_ ?_ <;> clear row₁ row₂ row₄ col₁ col₂ col₃ col₄ <;>
          simp_all only [Candidate, Four, Nat.not_lt_zero, Nat.zero_sub, Nat.sub_zero,
            Nat.zero_mod, zero_ne_one, false_and, or_false, and_true, true_and,
            or_true, false_or, not_true_eq_false, not_false_eq_true] <;> omega
    · by_cases ha1 : a = 1
      · exact col₄ (by omega) (Or.inl (by omega))
      · by_cases hc : c = 1
        · by_cases hb : b = 1
          · have hd1 : d = 1 := by omega
            exact col₁ (by omega)
              (Or.inr (Or.inr (Or.inr ⟨by omega, by omega,
                Or.inr (Or.inl ⟨hd1, hc, Or.inl hb⟩)⟩)))
          · refine row₂ ?_ ?_ <;> clear row₁ row₂ row₄ col₁ col₂ col₃ col₄ <;>
          simp_all only [Candidate, Four, Nat.not_lt_zero, Nat.zero_sub, Nat.sub_zero,
            Nat.zero_mod, zero_ne_one, false_and, or_false, and_true, true_and,
            or_true, false_or, not_true_eq_false, not_false_eq_true] <;> omega
        · by_cases hb : b % 2 = 1
          · refine row₄ ?_ ?_ <;> clear row₁ row₂ row₄ col₁ col₂ col₃ col₄ <;>
          simp_all only [Candidate, Four, Nat.not_lt_zero, Nat.zero_sub, Nat.sub_zero,
            Nat.zero_mod, zero_ne_one, false_and, or_false, and_true, true_and,
            or_true, false_or, not_true_eq_false, not_false_eq_true] <;> omega
          · by_cases hdd : 1 < d
            · by_cases hcodd : c % 2 = 1
              · refine row₂ ?_ ?_ <;> clear row₁ row₂ row₄ col₁ col₂ col₃ col₄ <;>
          simp_all only [Candidate, Four, Nat.not_lt_zero, Nat.zero_sub, Nat.sub_zero,
            Nat.zero_mod, zero_ne_one, false_and, or_false, and_true, true_and,
            or_true, false_or, not_true_eq_false, not_false_eq_true] <;> omega
              · refine col₁ ?_ ?_ <;> clear row₁ row₂ row₄ col₁ col₂ col₃ col₄ <;>
          simp_all only [Candidate, Four, Nat.not_lt_zero, Nat.zero_sub, Nat.sub_zero,
            Nat.zero_mod, zero_ne_one, false_and, or_false, and_true, true_and,
            or_true, false_or, not_true_eq_false, not_false_eq_true] <;> omega
            · by_cases hcodd : c % 2 = 1
              · refine col₂ ?_ ?_ <;> clear row₁ row₂ row₄ col₁ col₂ col₃ col₄ <;>
          simp_all only [Candidate, Four, Nat.not_lt_zero, Nat.zero_sub, Nat.sub_zero,
            Nat.zero_mod, zero_ne_one, false_and, or_false, and_true, true_and,
            or_true, false_or, not_true_eq_false, not_false_eq_true] <;> omega
              · by_cases hc2 : c = 2
                · by_cases hb2 : b = 2
                  · have hd1 : d = 1 := by omega
                    exact col₃ (by omega)
                      (Or.inr (Or.inr (Or.inr ⟨by omega, by omega,
                        Or.inr (Or.inl ⟨hd1, by omega, Or.inl (by omega)⟩)⟩)))
                  · refine col₁ ?_ ?_ <;> clear row₁ row₂ row₄ col₁ col₂ col₃ col₄ <;>
          simp_all only [Candidate, Four, Nat.not_lt_zero, Nat.zero_sub, Nat.sub_zero,
            Nat.zero_mod, zero_ne_one, false_and, or_false, and_true, true_and,
            or_true, false_or, not_true_eq_false, not_false_eq_true] <;> omega
                · refine col₃ ?_ ?_ <;> clear row₁ row₂ row₄ col₁ col₂ col₃ col₄ <;>
          simp_all only [Candidate, Four, Nat.not_lt_zero, Nat.zero_sub, Nat.sub_zero,
            Nat.zero_mod, zero_ne_one, false_and, or_false, and_true, true_and,
            or_true, false_or, not_true_eq_false, not_false_eq_true] <;> omega

private theorem aux_iff (fuel a b c d : ℕ) (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c)
    (hsum : a + b + c + d ≤ fuel) :
    crimLosingAux fuel (p4 a b c d) ↔ Candidate a b c d := by
  induction fuel generalizing a b c d with
  | zero =>
    exact iff_of_true trivial (Or.inl (by omega))
  | succ fuel ih =>
    rw [crimLosingAux]
    constructor
    · intro hl
      by_contra hn
      obtain ⟨e, f, g, h, hm, hp⟩ := has_candidate_move hba hcb hdc hn
      obtain ⟨hf, hg, hh, hlt⟩ := next_bounds hba hcb hdc hm
      have hmem := (followers a b c d (p4 e f g h) hba hcb hdc).mpr ⟨e, f, g, h, hm, rfl⟩
      exact (hl _ hmem) ((ih e f g h hf hg hh (by omega)).mpr hp)
    · intro hp q hq
      obtain ⟨e, f, g, h, hm, rfl⟩ := (followers a b c d q hba hcb hdc).mp hq
      obtain ⟨hf, hg, hh, hlt⟩ := next_bounds hba hcb hdc hm
      exact fun hl => no_candidate_move hba hcb hdc hp hm ((ih e f g h hf hg hh (by omega)).mp hl)

private theorem losing_iff (a b c d : ℕ) (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) :
    crimLosing (p4 a b c d) ↔ Candidate a b c d := by
  rw [crimLosing, sum_p4]
  exact aux_iff _ _ _ _ _ hba hcb hdc le_rfl

theorem four_part : wishpool_target_prop := by
  intro a b c d hd hdc hcb hba
  have hp : p4 a b c d = [a, b, c, d] := by
    simp [p4, show a ≠ 0 by omega, show b ≠ 0 by omega,
      show c ≠ 0 by omega, show d ≠ 0 by omega]
  rw [← hp, losing_iff a b c d hba hcb hdc]
  simp [Candidate, Four, show a ≠ 0 by omega, show c ≠ 0 by omega,
    show d ≠ 0 by omega, show 0 < d by omega, Nat.even_iff, Nat.odd_iff]

end CrimBridge
