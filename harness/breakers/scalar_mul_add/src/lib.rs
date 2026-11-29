#[inline(never)]
fn fused_f32(left: f32, right: f32) -> f32 {
    left.mul_add(right, -1.0)
}

#[inline(never)]
fn fused_f64(left: f64, right: f64) -> f64 {
    left.mul_add(right, -1.0)
}

#[test]
fn scalar_mul_add_rounds_once() {
    // The exact product is 1 - epsilon squared. Rounding the product first would give 1.
    assert_eq!(fused_f32(1.0 + f32::EPSILON, 1.0 - f32::EPSILON), -f32::EPSILON * f32::EPSILON);
    assert_eq!(fused_f64(1.0 + f64::EPSILON, 1.0 - f64::EPSILON), -f64::EPSILON * f64::EPSILON);
}
