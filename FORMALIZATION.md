# Chapter 1 形式化对照表（Book ↔ Lean 4）

> 蓝本文稿：[`CHAPTER_1_Principles.md`](CHAPTER_1_Principles.md)
> Lean 工程根目录：`Chapter1.lean`，各模块位于 `Chapter1/`。
> 工具链：Lean 4 `v4.33.1` + Mathlib（路径依赖 `../mathlib4`）。

## 0. 构建与检查

```bash
lake build                      # 构建全部 Chapter1 模块
lake build Chapter1.Maxwell     # 只构建某个模块及其依赖
```

所有证明均不含 `sorry`、`admit` 或 `axiom`。物理定律（库仑定律、法拉第定律等）
不作为 Lean `axiom` 引入，而是作为定义、结构或定理假设出现；由它们推出的数学结论
则作为定理证明。

## 1. 公理/基本假设的建模方式

| 原书 | 内容 | Lean 中的建模 |
|---|---|---|
| A1 (1.4) | 库仑定律 | `coulombField`, `coulombForce`（`Basic.lean`, `Electrostatics.lean`）；`norm_coulombField`, `coulombForce_antisymm` |
| A2 (1.6–1.9) | 叠加原理 | `fieldOf`, `potentialOf`（有限点电荷系）；`fieldOf_union'`, `potentialOf_union'` |
| A3 (1.131–1.135) | 电荷守恒 | `ChargeConservation`（`Maxwell.lean`）；`ChargeRelaxation.lean` 中的松弛方程 |
| A4 (1.80–1.85, 1.110–1.111) | 毕奥–萨伐尔/安培定律 | `biotSavartKernel`, `vecPotKernel`, `curl_vecPotKernel`（`BiotSavart.lean`）；`AmpereQuasistatic`（`Maxwell.lean`） |
| A5 (1.65) | 欧姆定律与本构关系 | `Constitutive`（`Maxwell.lean`）；`div_smul` |
| A6 (1.178–1.180) | 法拉第定律 | `Faraday`（`Maxwell.lean`）；`RingInduction.lean` 中的细环方程 |
| A7 (1.173–1.174) | 位移电流假设 | `AmpereMaxwell`（`Maxwell.lean`） |
| A8 (1.259, 1.261) | 准静态近似 | `AmpereQuasistatic`；`quasistationary_volume_charge`, `quasistationary_surface_charge` |

## 2. 定义对照

| 编号 | 定义 | Lean 声明 | 模块 |
|---|---|---|---|
| D1 (1.1–1.3) | 体/面/线电荷密度 | 连续电荷分布未形式化；有限点电荷系由 `fieldOf`, `potentialOf` 表示 | `Basic.lean` |
| D2 (1.8) | 电场强度 | `coulombField`, `fieldOf` | `Basic.lean` |
| D3 (1.13–1.14) | 立体角 | 未直接形式化；球面通量计算见 `Flux.lean` | — |
| D4 (1.29) | 电通量 | `sphereFlux`, `sphereFluxIntegrand`（球面情形） | `Flux.lean` |
| D5 (1.40) | 电压/电动势 | `voltage` | `Basic.lean`, `Voltage.lean` |
| D6 (1.51–1.56) | 电势 | `coulombPotential`, `potentialOf`, `gradient` | `Basic.lean`, `Gradient.lean` |
| D7 (1.65–1.66) | 电流密度/电流/电导率 | `EMField.j`, `Constitutive`；一维连续条件见 `surface_charge_interface` | `Maxwell.lean` |
| D8 (1.92–1.96) | 磁矢势 | `vecPotKernel`, `curl_vecPotKernel` | `BiotSavart.lean` |
| D9 (1.121) | 磁偶极矩 | 未形式化具体偶极场公式 | — |
| D10 (1.173–1.174) | 位移电流 | `AmpereMaxwell` | `Maxwell.lean` |
| D11 (1.151, 1.167) | 松弛时间 | `relaxationTime`, `surfaceRelaxationTime` | `ChargeRelaxation.lean` |
| D12 (1.262–1.265, 1.288) | 复振幅、同相/正交分量 | `inPhase`, `quadrature`, `complex_eq_inPhase_add_quadrature`, `complex_eq_norm_mul_exp_arg` | `Harmonic.lean` |
| D13 (1.268–1.271) | 波数、趋肤深度 | 仅在文稿中整理，未单独形式化 | — |
| D14 (1.276, 1.282) | 磁型/电型矢量势 | 静态矢量势的规范结论见 `Potentials.lean` | `Potentials.lean` |
| D15 (1.303–1.319) | 频率域/时间域响应、Duhamel 积分 | `duhamelIntegral` | `Response.lean` |

## 3. 定理对照

### 3.1 矢量微积分恒等式（`Chapter1/VectorCalculus.lean`）

| 原书公式 | 内容 | Lean 声明 |
|---|---|---|
| (1.37), (1.59)–(1.61) | `div (∇f) = Δf` | `div_grad_eq_laplacian` |
| (1.48) | `curl (∇f) = 0` | `curl_gradient_eq_zero` |
| (1.105)–(1.106) | `div (curl F) = 0` | `div_curl_eq_zero` |
| (1.255)–(1.256) 推导核心 | `curl (curl F) = ∇(div F) - ΔF` | `curl_curl_eq_grad_div_sub_laplacian` |
| — | 散度的乘积法则 `div(σV) = σ div V + ∇σ·V` | `div_smul`（`Maxwell.lean`） |

### 3.2 静电学（`Chapter1/Basic.lean`, `Gradient.lean`, `Voltage.lean`, `Electrostatics.lean`）

| 原书公式 | 内容 | Lean 声明 |
|---|---|---|
| (1.4), (1.9) | 库仑场反平方律 | `norm_coulombField`, `coulombForce_antisymm` |
| (1.41)–(1.43) | 库仑势的梯度给出库仑场 | `hasGradientAt_coulombPotential`, `coulombField_eq_neg_gradient` |
| (1.44)–(1.46) | 路径无关、零环流 | `voltage_coulombField_path_independent`, `voltage_closed_path_zero` |
| (1.51)–(1.58) | 电势叠加、`E = -∇U` | `fieldOf_eq_neg_gradient_potential`, `potentialOf` |
| (1.54) | 电压 = 电势差 | `voltage_eq_potential_sub`, `voltage_coulombField_eq_potential_sub`, `voltage_fieldOf_eq_potential_sub` |
| (1.59), (1.37) | 泊松方程 ⇒ `div E = ρ/ε₀` | `divergence_neg_gradient_of_poisson`（`Potentials.lean`） |
| (1.31) | 点电荷球面通量 `e/ε₀` | `sphereFlux_coulomb`（`Flux.lean`） |
| (1.104), (1.110) | 矢量势泊松方程 ⇒ `curl H = j` | `curl_curl_of_vector_potential`（`Potentials.lean`） |

**未形式化**：一般体/面/线连续电荷分布的积分、立体角与一般曲面积分、面电荷法向跳跃 (1.23)/(1.38)、
静电感应积分方程 (1.25)–(1.28)、一般高斯通量定理 (1.32)–(1.34)、与 `Potentials.lean` 相关的界面条件。
这些结果在文稿中完整整理；Lean 中只给出可严格处理且无需测度/分布论的模型情形（有限点电荷、球面通量）。

### 3.3 毕奥–萨伐尔与磁场（`Chapter1/BiotSavart.lean`）

| 原书公式 | 内容 | Lean 声明 |
|---|---|---|
| (1.80), (1.93) | 电流元矢量势与毕奥–萨伐尔核 | `vecPotKernel`, `biotSavartKernel` |
| (1.92) | `H = curl A`（电流元情形） | `curl_vecPotKernel` |
| (1.105)–(1.106) | `div H = 0`（电流元远处） | `div_biotSavartKernel` |
| (1.86)–(1.87) | `∇(1/|x-p|) = -(x-p)/|x-p|³` | `gradient_inv_dist`, `gradient_const_mul_inv_dist` |
| — | `curl(g J) = ∇g × J` | `curl_smul_const` |

**未形式化**：直线电流、圆电流环轴线场与磁偶极子远区场的积分计算 (1.117)–(1.130)；
连续体电流的积分形式 `A` 与 `curl A = H` 的一般交换积分-微分证明。

### 3.4 电荷守恒与导电介质中的电荷（`Chapter1/ODE.lean`, `Maxwell.lean`, `MaxwellConsequences.lean`, `ChargeRelaxation.lean`）

| 原书公式 | 内容 | Lean 声明 |
|---|---|---|
| (1.70) | 准静态 `curl H = j ⇒ div j = 0` | `div_j_eq_zero_of_ampereQuasistatic`, `div_j_eq_zero_of_ampere_of_static_D` |
| (1.75), (1.138) | 体电荷 `ρ = -ε₀ (∇σ·E)/σ` | `volume_charge_relation`, `volume_charge_eq` |
| (1.78), (1.141), (1.143) | 界面电荷公式 | `surface_charge_interface`, `surface_charge_eq_jump` |
| (1.148) | 体电荷微分方程 | `volume_charge_ode_time` |
| (1.149)–(1.151) | 均匀介质指数衰减 | `uniform_charge_ode`, `volume_charge_decay` |
| (1.153)–(1.156) | 非均匀介质一般解 | `volume_charge_general_solution`, `eq_linOdeSol` |
| (1.162) | 准静态体电荷 | `quasistationary_volume_charge` |
| (1.166) | 面电荷微分方程 | `surface_charge_ode_algebra` |
| (1.168) | 面电荷衰减 | `surface_charge_decay` |
| (1.169) | 准静态面电荷 | `quasistationary_surface_charge` |
| — | 一阶线性 ODE 存在唯一性 | `eq_exp_mul_of_hasDerivAt`, `linear_ode_unique`, `hasDerivAt_linOdeSol` |
| (1.131)–(1.135), (1.173)–(1.177) | `div(curl H)=0`、`curl H=j+∂D/∂t`、`div D=ρ` 在散度与时间导数可交换时推出电荷守恒 | `DivTimeCommutes`, `chargeConservation_of_ampereMaxwell`, `div_j_eq_neg_timeDeriv_charge_of_ampereMaxwell` |
| T22 | 准静态 `curl H=j` 与电荷守恒兼容时必有 `∂ρ/∂t=0`，故时变电荷迫使恢复位移电流 | `timeDeriv_charge_eq_zero_of_ampereQuasistatic` |

上述位移电流必要性结论把空间散度与时间导数的交换律显式写成 `DivTimeCommutes`
（或场的相应正则性）假设。**未形式化**：指数/正弦激励的显式非齐次解
（正弦精确解在文稿给出，Lean 中只证了准静态代数形式）。

### 3.5 法拉第定律与细环感应电流（`Chapter1/RingInduction.lean`, `RingTransients.lean`）

| 原书公式 | 内容 | Lean 声明 |
|---|---|---|
| (1.215) | 细环方程 `I' + I/τ₀ = -ψ₀'/L` | `RingEquation` |
| (1.216) | 一般解 | `ring_current_solution` |
| (1.218)–(1.219), (1.229) | 自由衰减 | `ring_current_decay` |
| (1.217), (1.220)–(1.223) | 线性斜坡电流 | `rampFlux`, `rampCurrentMid`, `ringEquation_rampCurrentMid`, `ramp_current_mid` |
| (1.234) | 正弦稳态系数 | `acCosCoef`, `acSinCoef`, `ringCurrentAC`, `ringEquation_ringCurrentAC` |
| (1.235)–(1.238) | 同相/正交分解、振幅 | `ringCurrentAC_decomposition`, `ringCurrentAC_amplitude_sq`, `ringCurrentAC_amplitude` |
| (1.239) | 低频主项因子分解 | `acCosCoef_eq_low`, `acSinCoef_eq_low` |
| (1.220)–(1.223) | 完整分段斜坡解、两个拐点处的连续性与匹配值 | `postRampCurrent`, `rampCurrent`, `rampCurrentMid_at_tr_eq_postRampCurrent`, `continuous_rampCurrent`, `continuousAt_rampCurrent_zero`, `continuousAt_rampCurrent_tr` |
| (1.220)–(1.223) | 分段区间上的细环方程与初值 | `rampCurrent_eq_mid_of_nonneg_of_le`, `rampCurrent_eq_post_of_le`, `rampCurrent_hasDerivAt_of_neg`, `rampCurrent_hasDerivAt_of_mid`, `rampCurrent_hasDerivAt_of_gt`, `rampCurrent_zero` |
| (1.226)–(1.227) | 斜坡结束时的通量/能量积分恒等式 `R∫₀^{tr}I dt + L I(tr)=ψ₀` | `ramp_energy_identity` |
| (1.224)–(1.225), (1.230) | 短斜坡归一化极限与阶跃极限 | `tendsto_rampCurrentMid_scaled`, `tendsto_rampCurrentMid_at_end`, `tendsto_postRampCurrent_fixed`, `tendsto_postRampCurrent_fixed_exp` |
| (1.229) | 斜坡结束后的自由指数衰减 | `ringEquation_postRampCurrent_zero`, `postRampCurrent_free_decay`, `postRampCurrent_free_decay_from_ramp` |

分段解在每个区间内满足相应方程；两个斜坡拐点处只断言连续性与匹配值
（那里右端强迫项发生跳跃，不要求两侧导数相等）。
**未形式化**：多环耦合系统 (1.240)–(1.242) 与早期/高频渐近 (1.243)–(1.245)、
相位 `tan φ` 的具体表达式，以及连续体极限 (1.244)–(1.245)。

### 3.6 响应关系、复振幅与 Duhamel 积分（`Chapter1/Harmonic.lean`, `Response.lean`）

| 原书公式 | 内容 | Lean 声明 |
|---|---|---|
| (1.263) | Euler 公式 | `euler_formula`, `exp_mul_I_re`, `exp_mul_I_im` |
| (1.288) | 复振幅 = 同相 + i 正交 | `complex_eq_inPhase_add_quadrature` |
| (1.300) | 振幅-相位极坐标形式 | `complex_eq_norm_mul_exp_arg`, `inPhase_eq_norm_mul_cos`, `quadrature_eq_norm_mul_sin`, `norm_sq_eq_inPhase_sq_add_quadrature_sq` |
| (1.317)–(1.318) | Duhamel 积分及其分部积分形式 | `duhamelIntegral`, `duhamel_integration_by_parts` |

**未形式化**：同相/正交分量的 Hilbert 变换（Kramers–Kronig 关系）(1.298)–(1.299)、
振幅-相位变换 (1.301)–(1.302)、Cauchy 积分公式 (1.291)–(1.297)、
Fourier 变换与阶跃激励瞬变响应公式 (1.303)–(1.316)、Duhamel 积分的存在性/收敛性。

### 3.7 麦克斯韦方程组与势函数

- `Maxwell.lean` 定义了时变场结构 `EMField` 以及 `Faraday`, `AmpereMaxwell`,
  `AmpereQuasistatic`, `GaussE`, `GaussB`, `ChargeConservation`, `Constitutive`。
- `MaxwellConsequences.lean` 证明了在显式混合偏导正则性下 Ampère–Maxwell 与
  Gauss 定律推出电荷守恒，以及准静态场与电荷守恒相容时时变电荷必须为零（T22）。
- `Wave.lean` 由上述场方程与矢量恒等式推出电报方程、准静态扩散方程、源区外的
  波动方程和静态极限；时间/空间导数交换及所需可微性都写成显式假设。
- `Potentials.lean` 证明了静态势表示的两个代数结论：
  `divergence_neg_gradient_of_poisson` 与 `curl_curl_of_vector_potential`。

| 原书公式 | 内容 | Lean 声明 |
|---|---|---|
| (1.255)–(1.256) | 均匀介质、无自由电荷区的电报方程 | `timeDeriv2`, `TimeCurlCommutes`, `telegraph_E`, `telegraph_H` |
| (1.261) | 准静态扩散方程 `ΔE=μσ∂E/∂t`, `ΔH=μσ∂H/∂t` | `diffusion_E`, `diffusion_H` |
| (1.261) | 由全 Ampère–Maxwell 在 `∂D/∂t=0` 或 `ε=0` 时取准静态极限 | `diffusion_E_of_static_D`, `diffusion_H_of_static_D`, `diffusion_E_of_zero_permittivity`, `diffusion_H_of_zero_permittivity`, `ampereQuasistatic_of_static_D`, `ampereQuasistatic_of_zero_permittivity` |
| (1.255)–(1.256) 的 `σ=0` 情形 | 无损媒质源区外的波动方程 | `wave_E_vacuum`, `wave_H_vacuum` |
| (1.257)–(1.261) | 静态极限 `∂E/∂t=0` 或 `∂H/∂t=0` 时 `ΔE=0` / `ΔH=0` | `laplace_E_of_static`, `laplace_H_of_static` |

**未形式化**：谐波亥姆霍兹方程 (1.273)、磁型/电型矢量势的规范与亥姆霍兹方程
(1.275)–(1.286)、积分形式与界面条件 (1.246)–(1.260) 的一般形式。
这些方程的代数推导在文稿 §3.5 中完整给出；Lean 已严格证明其中所需的矢量恒等式
`curl_curl_eq_grad_div_sub_laplacian` 与 `div_curl_eq_zero`，以及本节列出的微分方程推导。

## 4. 模块依赖

```
Basic
 ├── Gradient ─┬── Voltage ── Electrostatics ── Flux
 │             └── BiotSavart (also imports VectorCalculus)
 ├── VectorCalculus ─┬── Maxwell ─┬── MaxwellConsequences
 │                   │            ├── Wave
 │                   │            └── ChargeRelaxation (also imports ODE)
 │                   └── Potentials
 ├── ODE ─┬── RingInduction ── RingTransients
 │        ├── Response
 │        └── ChargeRelaxation
 └── Harmonic
```

`Chapter1.lean` 为根模块，统一导出以上所有模块。
