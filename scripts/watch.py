#!/usr/bin/env python3
"""监听项目输入文件，保存后自动运行 make all；Ctrl+C 退出。"""

from pathlib import Path
import os
import subprocess
import time


ROOT = Path(__file__).resolve().parents[1]
POLL_INTERVAL = 0.3
SAVE_DELAY = 0.5
IGNORED_DIRS = {"build", "__pycache__", "node_modules"}
SOURCE_SUFFIXES = {
    ".typ", ".bib", ".yml", ".yaml", ".toml", ".json", ".csv", ".xml", ".txt",
    ".png", ".jpg", ".jpeg", ".svg", ".gif", ".webp", ".avif", ".pdf",
    ".otf", ".ttf", ".ttc", ".woff", ".woff2", ".wasm",
}


def log(message):
    print(f"[{time.strftime('%H:%M:%S')}] {message}", flush=True)


def snapshot():
    """记录路径和文件状态，也能识别新增、删除及编辑器的原子保存。"""
    files = {}
    for directory, dirs, names in os.walk(ROOT):
        dirs[:] = [name for name in dirs
                   if not name.startswith(".") and name not in IGNORED_DIRS]
        for name in names:
            path = Path(directory) / name
            relative = path.relative_to(ROOT)
            if name.startswith(".") or relative in (Path("main.pdf"), Path("main.txt")):
                continue
            if name != "Makefile" and path.suffix.lower() not in SOURCE_SUFFIXES:
                continue
            try:
                stat = path.stat()
            except FileNotFoundError:
                # 文件可能在扫描期间被编辑器删除或替换。
                continue
            files[relative] = (stat.st_mtime_ns, stat.st_size, stat.st_ino)
    return files


def build():
    log("运行 make all …")
    result = subprocess.run(["make", "--no-print-directory", "all"], cwd=ROOT)
    if result.returncode == 0:
        log("编译成功，等待文件变化。")
    else:
        log(f"编译失败（退出码 {result.returncode}），修正并保存后会自动重试。")


def main():
    log(f"监听目录：{ROOT}；按 Ctrl+C 停止。")
    previous = snapshot()
    build()
    changed_at = None
    while True:
        time.sleep(POLL_INTERVAL)
        current = snapshot()
        if current != previous:
            previous = current
            changed_at = time.monotonic()
        if changed_at is not None and time.monotonic() - changed_at >= SAVE_DELAY:
            build()
            # 保留编译前的快照，使编译期间发生的修改也能触发下一次构建。
            changed_at = None


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        log("已停止监听。")
    except FileNotFoundError as error:
        log(f"无法运行：{error}。请确认已安装 make。")
        raise SystemExit(1)
