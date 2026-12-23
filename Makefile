TYPST ?= typst
FLAGS = --root . --font-path fonts --ignore-system-fonts

.PHONY: all watch check clean
all:
	@mkdir -p build
	$(TYPST) compile $(FLAGS) main.typ build/main.pdf

watch:
	python3 scripts/watch.py

check: all
	python3 scripts/check.py

clean:
	rm -f build/main.pdf build/main.txt
	rm -rf build/check
