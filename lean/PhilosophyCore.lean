/-
  体系骨架：两条链 + 一个薄桥
  ==================================================================
  这个文件不是"完成的体系"，是"证明体系化可做的一小步"。
  它做三件事：
    1. 把不可证的东西写成显式公理（axiom），不再藏进定义
    2. 让定理真的引用前面的定理（造出依赖边）
    3. 把"两仪 / 五行 / 主体是三个孤岛"写成可检查的结构

  对比：前两个文件（YinYangWuXing.lean, Subjectivity.lean）
        23 条定理，定理→定理依赖边 = 0。
        本法试图把 0 变成非 0。
-/

/-! ## §0 公理层：三条不可证的东西，显式声明

  前一版把"阈值"和"他者"藏进了函数参数。那不是体系，那是回避。
  体系的第一条要求：把不能证的，摆在最上面。 -/

/-- 阈值类型（"什么算疼"必须外部给定） -/
axiom Eps : Type
/-- 不可协商的那一个阈值（命） -/
axiom eps0 : Eps
/-- 他者类型（记账的另一端） -/
axiom Witness : Type
/-- 至少存在一个他者 -/
axiom aWitness : Witness

/-! ## §1 链 A：二的幂（太极 → 两仪 → 四象 → 八卦） -/

structure TaiJi where
  energy : Nat

inductive LiangYi where
  | yin
  | yang
deriving DecidableEq, Repr

/-- 太极分两仪：这一步用的是"有没有动"，是全篇唯一一次从连续到离散 -/
def LiangYi.ofTaiJi (t : TaiJi) : LiangYi :=
  if t.energy > 0 then .yang else .yin

def LiangYi.neg : LiangYi → LiangYi
  | .yin => .yang
  | .yang => .yin

theorem LiangYi.neg_neg (x : LiangYi) : LiangYi.neg (LiangYi.neg x) = x := by
  cases x <;> rfl

theorem LiangYi.neg_ne (x : LiangYi) : LiangYi.neg x ≠ x := by
  cases x <;> decide

/-- 依赖边 1：这条不新证任何东西，它是靠 neg_neg 重写出来的 -/
theorem LiangYi.neg_three (x : LiangYi) :
    LiangYi.neg (LiangYi.neg (LiangYi.neg x)) = LiangYi.neg x := by
  rw [LiangYi.neg_neg]

/-- 四象 = 两仪的序对（自觉的"广义定义"，不是新类型） -/
def SiXiang := LiangYi × LiangYi

def SiXiang.toNat : SiXiang → Nat
  | (.yin, .yin) => 0
  | (.yin, .yang) => 1
  | (.yang, .yin) => 2
  | (.yang, .yang) => 3

theorem SiXiang.card_four (q : SiXiang) : SiXiang.toNat q < 4 := by
  cases q with
  | mk a b => cases a <;> cases b <;> decide

/-- 八卦 = 三爻（初爻为最高位，与先天次序一致） -/
def Gua := Fin 3 → LiangYi

def Gua.toNat (g : Gua) : Nat :=
  (if g 0 = .yang then 4 else 0) +
  (if g 1 = .yang then 2 else 0) +
  (if g 2 = .yang then 1 else 0)

def qian : Gua := fun _ => .yang
def kun : Gua := fun _ => .yin

#eval [Gua.toNat qian, Gua.toNat kun]   -- 期望 [7, 0]

/-! ## §2 链 B：五行（生 → 克） -/

inductive WuXing where
  | mu | huo | tu | jin | shui
deriving DecidableEq, Repr

def WuXing.sheng : WuXing → WuXing
  | .mu => .huo
  | .huo => .tu
  | .tu => .jin
  | .jin => .shui
  | .shui => .mu

/-- 克 = 生两步。注意这是个定义，所以下面的等式是 rfl ——
    强度来自"只能这么写"，不是来自证明（见《圆桌 Lean 与哲学》第④轮） -/
def WuXing.ke (x : WuXing) : WuXing := WuXing.sheng (WuXing.sheng x)

theorem WuXing.ke_eq_sheng_sheng (x : WuXing) :
    WuXing.ke x = WuXing.sheng (WuXing.sheng x) := rfl

theorem WuXing.sheng_five (x : WuXing) :
    WuXing.sheng (WuXing.sheng (WuXing.sheng (WuXing.sheng (WuXing.sheng x)))) = x := by
  cases x <;> rfl

/-- 依赖边 2：交换律是靠 ke_eq_sheng_sheng 重写出来的，不是新事实 -/
theorem WuXing.sheng_ke_comm (x : WuXing) :
    WuXing.sheng (WuXing.ke x) = WuXing.ke (WuXing.sheng x) := by
  rw [WuXing.ke_eq_sheng_sheng, WuXing.ke_eq_sheng_sheng]

/-! ## §3 桥：两条链共享什么？

  这是整个体系最薄弱的一环，所以专门用一个类型把它写出来。 -/

/-- 环：任何"有限循环系统"的公共接口 -/
structure Cycle (α : Type) where
  step : α → α
  period : Nat

def cycA : Cycle LiangYi := { step := LiangYi.neg, period := 2 }
def cycB : Cycle WuXing := { step := WuXing.sheng, period := 5 }

/-- 桥是薄的：两者都是循环，但周期不同 ——
    所以桥只传递"都是循环"这一句，不传递任何实质结构。 -/
theorem bridge_thin : cycA.period ≠ cycB.period := by decide

/-- 而"二的幂"与"五"之间没有更深的关系，这是理论的事实，不是技术的缺陷：
    2 与 5 互质，所以两个环不能嵌入彼此，只能各自成环。 -/
theorem two_five_coprime : Nat.gcd 2 5 = 1 := rfl

/-! ## §4 主体：第三个孤岛，只挂在公理层上 -/

structure Machine where
  base : Eps
  layers : Nat

/-- 合法更新：签名里没有 base，所以改不了 base -/
def Machine.revise (m : Machine) (n : Nat) : Machine :=
  { base := m.base, layers := n }

theorem Machine.base_survives (m : Machine) (n : Nat) :
    (m.revise n).base = m.base := rfl

/-! ## 缺席清单（体系还缺什么）

  这不是 TODO，是"体系为何还不成立"的清单：

  1. **没有定义链跨越三岛**
     阴阳 → 五行 → 主体，三者之间没有一条 `def` 把它们连起来。
     本文只能证明"它们各自是有限循环系统"（§3），这是桥，不是根。

  2. **没有一致性模型**
     公理层（Eps / Witness）没有给实例。理论要成立，必须能给出一个
     具体模型同时满足全部公理。这一步没做，所以"体系"目前是悬空的。

  3. **没有把 12 条主体性定理接上来**
     Subjectivity.lean 里的 quorum / 视角 / 谎言半衰期，
     与本文的 Machine 之间没有任何依赖——它们是并列的，不是推出的。

  4. **语义仍然在门外**
     "肝属木"这类跨域映射，在 Lean 里只能写成 `parameter`，
     无法被验证。这是《形式化边界》已经判定过的天花板。
-/
